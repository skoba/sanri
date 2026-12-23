"""第3節の区分対別の再探索。索引・文字列のヒットは判定根拠に自動昇格しない。"""

from collections import defaultdict
import re

from .fee_ledger import read_index
from .local_pdf import verified_pdf_pages
from .notice_revisions import load_revisions, revisions_for
from .pdf_sources import LOCAL
from .procedure_master import require
from .r08_inventory import compact

MONTH_SCOPE = "primary/D215/note/6"


def previous_issue(group):
    if group["issue"] in ("単位未確定", "条項未同定"):
        return group["issue"]
    if group["table"] == "inclusion" and MONTH_SCOPE in group["refs"] and group["unit"] == "3":
        return "単位未確定"


def recheck(groups, pages, notice, day):
    targets = [g for g in groups if previous_issue(g)]
    codes = sorted({item[0] for g in targets for item in g["items"]})
    root = LOCAL / "mhlw/r08"
    rev = load_revisions()
    qa = read_index("clarification-index.json")
    require(rev and rev["as_of"] == qa["as_of"] == day.isoformat(), "基準日の索引が必要")
    documents = {}
    for doc in rev["amendments"]:
        if doc["superseded"] or doc["effective_from"] > rev["as_of"]:
            continue
        source = doc["source"]
        raw = verified_pdf_pages(root / "amendments" / source["path"], source["sha256"])
        documents[source["path"]] = [compact(s) for s in raw]
    questions = defaultdict(list)
    sources = {x["path"]: x for x in qa["sources"]}
    cache = {}
    for q in qa["questions"]:
        selected = set(codes).intersection(q["codes"])
        if not selected or q["issued_on"] > qa["as_of"]:
            continue
        name = q["document"]
        if name not in cache:
            folder = root if name.startswith("clarification-01-") else root / "clarifications"
            cache[name] = verified_pdf_pages(folder / name, sources[name]["sha256"])
        for code in selected:
            questions[code].append(dict(q, page_text=cache[name][q["page"]-1]))
    fee = read_index("fee-index.json")["rows"]
    blocks = read_index("notice-index.json")["blocks"]
    # 区分の通知ブロックがない場合にも他条項からの明示参照を探す。
    texts = {"primary": {n: compact(pages[n-1]) for n in range(193, 211)},
             "notice": {n: compact(notice[n-1]) for n in range(404, 446)}}
    searches = {}
    for d in codes:
        i, = [i for i, row in enumerate(fee) if row["code"] == d]
        first, last = fee[i]["page"], fee[i+1]["page"]
        spans = [(b["start"]["page"], b["end"]["page"]) for b in blocks
                 if b["chapter"] == 2 and d in b["codes"]]
        pattern = re.compile(re.escape(d) + r"(?![0-9]|-[0-9])")
        revisions = revisions_for(d, rev)
        mentions = {k: [n for n, s in data.items() if pattern.search(s)] for k, data in texts.items()}
        searches[d] = dict(primary=[first, last], notice=spans, mentions=mentions,
                           amendments={k: [n for n, s in enumerate(v, 1) if pattern.search(s)]
                                       for k, v in documents.items()},
                           indexed=revisions, questions=questions[d])
    pairs = defaultdict(list)
    for g in targets:
        pair = list(dict.fromkeys(x[0] for x in g["items"]))
        hits = {}
        for d in pair:
            primary = searches[d]["primary"]
            for kind, spans in (("primary", [primary]), ("notice", searches[d]["notice"])):
                hits[kind, d] = [n for lo, hi in spans for n in range(lo, hi+1)
                                 if any(t in texts[kind][n] for t in pair +
                                        ["同時", "同日", "含まれ", "算定できない", "一連", "限り"])]
        pairs["/".join(x[0] for x in g["items"])].append(dict(
            previous=previous_issue(g), group=g, candidate_pages={"/".join(k): v for k, v in hits.items()}))
    return dict(as_of=qa["as_of"], amendment_pages={k: [1, len(v)] for k, v in documents.items()},
                divisions=searches, pairs=pairs)
