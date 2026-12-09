"""検体検査項目表から通則8の原本確認候補を抽出する。"""

from collections import defaultdict
import json
from pathlib import Path
import re

from .fee_inventory import write_local

CATALOG = Path(__file__).resolve().parents[1] / "Sanri/SpecimenCatalog.lean"
MODE = re.compile(r"(?<!非)(半定量|定性|定量)(?=$|[（）・])")
ENTRY = re.compile(r"⟨\.(d\d+), (\d+), (\d+), \[([^\]]+)\],")


def candidates(catalog):
    """方式語だけを取り除き、区分・検体等の修飾を保ったまま照合する。"""
    grouped = defaultdict(list)
    for division, item, branch, names in ENTRY.findall(catalog):
        for name in json.loads(f"[{names}]"):
            modes = MODE.findall(name)
            base = re.sub(r"（(?:定性|半定量|定量)(?:・(?:定性|半定量|定量))+）", "", name)
            base = re.sub(r"(?<!非)(?:半定量|定性|定量)(?:・(?:半定量|定性|定量))*(?=$|[（）])",
                          "", base)
            grouped[division.upper(), base].append(
                {"item": int(item), "branch": int(branch), "name": name, "modes": modes})
    return [
        {"division": division, "base": base, "entries": entries}
        for (division, base), entries in grouped.items()
        if len({mode for entry in entries for mode in entry["modes"]}) >= 2
        or (any(entry["modes"] for entry in entries) and any(not entry["modes"] for entry in entries))
    ]


def main():
    print(write_local(candidates(CATALOG.read_text(encoding="utf-8")),
                      name="3a-4z-catalog-candidates.json"))


if __name__ == "__main__":
    main()
