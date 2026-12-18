# 電子点数表の参照資料

[医科及び歯科電子点数表の配布ページ](https://www.hpdx.or.jp/seikyushiharai/tensuhyo/ikashika/index.html)から各利用者が取得した資料を、ローカルで保存・参照するためのフォルダです。公式資料とその変換・正規化・抜粋データはGit管理から除外し、GitHubには公開しません。このフォルダから公開するのは本READMEだけです。

リポジトリをcloneしても資料は含まれません。提供元の利用条件を確認の上、配布ページから対象版のZIP・手引きPDFを取得して配置してください。以下の保存先は、このREADMEからのローカル相対パスです。

## ローカル参照用に取得した版

| 資料 | 配布ページの公開日 | 保存先 |
| --- | --- | --- |
| 医科電子点数表テーブル・令和8年度版 | 2026-10-13 | `ika/2026-10-13/tensuhyo_02.zip` |
| 活用の手引き（医科） | 2026-07-24 | `ika/2026-10-13/tensuhyo_01.pdf` |
| ファイル一覧表（ZIP内の資料） | 上記ZIPに同梱 | `ika/2026-10-13/tables/00ファイル一覧表（医科）.pdf` |

取得日は2026-10-22です。ローカルの `ika/2026-10-13/sources.json` に取得元URL、取得日時、ファイルサイズ、SHA-256、CSVの行数・列数を記録しています。更新時には別の日付のフォルダに保存して、既存の版を残します。配布ページの資料は更新されるため、再取得時は対象の公開日・版を確認してください。

## 展開したテーブル

`ika/2026-10-13/tables/` のCSVは、検索・閲覧用に**CP932からUTF-8へ変換し、改行をLFに統一**しています。ヘッダーは追加せず、項目の順序・値は維持しています。配布時のバイト列は原本ZIPに残しています。日本語ファイル名もCP932として復元しています。

| ファイル | 行数 |
| --- | ---: |
| 01 補助マスターテーブル.csv | 11,835 |
| 02 包括テーブル.csv | 248,253 |
| 03-1 背反テーブル1.csv | 39,534 |
| 03-2 背反テーブル2.csv | 21,662 |
| 03-3 背反テーブル3.csv | 17,252 |
| 03-4 背反テーブル4.csv | 352 |
| 04 入院基本料テーブル.csv | 7,051 |
| 05 算定回数テーブル.csv | 6,350 |

リポジトリのルートから、名称や診療行為コードで検索できます。

```sh
rg -n -m 5 '検体検査判断料' 'tensuhyo/ika/2026-10-13/tables/01 補助マスターテーブル.csv'
rg -n '"111000110"' tensuhyo/ika/2026-10-13/tables
```

列の意味や背反テーブルの区分は手引きPDFを参照してください。これらは公式配布資料とその文字コード変換版であり、Sanri独自のLean定義とは区別して管理します。

点数等を持つ[診療行為マスター](https://www.hpdx.or.jp/seikyushiharai/tensuhyo/kihonmasta/index.html)は別配布です。取得と取込は[下記](#診療行為マスターを取り込む)のとおりです。また、CSVの有無だけで算定可否を判定せず、手引きの留意点と告示・通知の条件を併せて参照します。

取込・評価器の設計は [DESIGN.md](../DESIGN.md)、現CSVの列配置と解釈上の注意は [参照スキーマ](../docs/tensuhyo-schema.md)にまとめています。

## 本文・通知・疑義解釈のローカル資料

公式の参照先と確認範囲は [資料台帳](../docs/source-register.md)に記録しています。2026-10-22に次のPDFを `mhlw/r08/` へ取得し、URL・取得日時・SHA-256を同フォルダの `sources.json` に保存しました。これらもGit管理外です。

- `ika-primary.pdf`：医科点数表本文。資料台帳の本文PDF。
- `ika-notification-20261007.pdf`：医科留意事項、集約ページの1007訂正後。
- `clarification-01-20260323.pdf`：疑義解釈その1。

取得したPDF全体を確認済みという意味ではありません。疑義解釈の後続資料、訂正・廃止、各区分の対象期間を別に追跡します。

## 本文PDFからLean草案を作る

一度だけ、資料台帳の[別表第一・医科点数表PDF](https://www.mhlw.go.jp/content/12400000/001686842.pdf)を `tensuhyo/mhlw/r08/ika-primary.pdf` に置きます。リポジトリのルートで次を実行してください。Python 3.10以降、Popplerの `pdftotext`（Ubuntuの `poppler-utils` またはCUPS snap同梱版）、リポジトリ指定のLeanとLakeを使用します。

```sh
python3 -m tools.fee_inventory
python3 -m tools.notice_inventory
python3 -m tools.draft_fee D216-2
python3 -m tools.draft_fee A000 D007
```

取得日2026-10-22の登録版とPDFのSHA-256を照合し、物理ページ番号・抽出行番号付きで指定区分を取り出します。別の場所にある同じPDFには `--pdf パス` を指定できます。区分の開始と終端を特定できない場合はエラーになります。

通知索引がある場合は、登録版の通知PDFのSHA-256と頁数も検査してから通知を抽出します。

型検査が通ると、区分ごとに `tensuhyo/drafts/<区分番号>/<生成内容のハッシュ>/` が表示されます。

- `review.json` に、資料ID・版・URL・ハッシュ、該当頁、抽出した本文の各行と判定を記録します。`unresolved` は、原文に戻って書き起こす行です。表の折返しやルビは紙面上の位置も確認してください。
- `review.json` の `notice` に、通知の区分範囲・各段落の位置と該当行を記録します。索引に該当区分がなければ `not_found`、索引ファイルがなければ `index_missing` を記録します。併記見出しは共有範囲として表示します。
- `Draft.lean` には、定型に合う所定点数と区分全体に明記された患者単位の月上限の候補を、出典付きの制約として出力します。すべて未レビューの扱いです。複雑な区分では規則が0件でも、対応する本文を `review.json` で読めます。

次の実装依頼では「D007を本文から形式化」のように指定できます。レビュー時は区分外の通則、ただし書、通知・疑義解釈の適用を確認し、既存モデルとの対応と境界例を検証します。型検査の結果は生成したLeanの構文・型についての確認です。Lean草案の規則候補は本文から生成します。通知は個別の出典としてレビューし、疑義解釈は原資料を参照します。実データを含む草案とレビュー資料はこのフォルダ内に保存されます。

## 本文と通知の位置索引を再生成する

上記の登録版本文・通知PDFを配置し、リポジトリのルートで実行します。

```sh
lake build
python3 -m tools.fee_inventory
python3 -m tools.notice_inventory
python3 -m tools.specimen_backlog
git check-ignore tensuhyo/inventory/{fee-index,notice-index,notice-ledger-check,specimen-backlog}.json
```

出力先はGit管理外の `tensuhyo/inventory/` です。

- `fee-index.json` は本文の区分見出しと項・注の開始位置を持ちます。判定が難しい区分では、候補と問題を記録し、分母を未確定にします。
- `notice-index.json` は通知の区分・通則・段落の位置と抽出上の問題を持ちます。本文側だけ・通知側だけで見つかった区分も記録します。
- `notice-ledger-check.json` は公開Leanの通知参照について、位置が一意に見つかったID、見つからないID、候補が重複したIDを記録します。
- `specimen-backlog.json` は本文の第2章第3部第1節と第4節のD400台を対象に、工程3aで原文と照合する項・注・段落を記録します。公開Lean台帳のIDで対応を集計し、旧来の計算モデルだけにある規則は件数から除きます。索引で通知を特定できなかった区分の通知件数は未確定です。

位置情報はPopplerの物理頁・抽出行に対応します。番号の異常、対象外の資料、対応の判定単位は[索引の形式](../docs/tensuhyo-schema.md#本文・通知の位置索引)を参照してください。

## 全区分の残作業を見る

同じ登録版の本文PDFを使い、リポジトリのルートで実行します。

```sh
lake build
python3 -m tools.fee_inventory
python3 -m tools.fee_backlog
```

`inventory/fee-index.json` に出典・階層・見出しの位置、`inventory/medical-backlog.tsv` に枝番号ごとの既存実装と残作業を保存します。TSVはUTF-8のタブ区切りです。「種別＝区分」「既存実装との対応＝参照のみ」で、他区分から参照されていて個別料金が未実装の行を抽出できます。どちらも登録版と現在の対応表から再生成するファイルです。[件数と着手順](../docs/implementation-backlog.md)

## 診療行為マスターを取り込む

[医科診療行為マスターの配布ページ](https://www.hpdx.or.jp/seikyushiharai/tensuhyo/kihonmasta/kihonmasta_01.html)から、提供元の利用条件を確認の上で全件ファイルを取得し、公開日のフォルダに置きます。登録している版は次のとおりです。取得日は2026-11-26で、取得元URL・取得日時・サイズ・SHA-256は同フォルダの `sources.json` に記録しています。

| 資料 | 配布ページの公開日 | 保存先 |
| --- | --- | --- |
| 医科診療行為マスター・全件ファイル | 2026-11-02 | `master/2026-11-02/s_ALL20261102.zip` |
| 同日の改定分ファイルと内容説明 | 2026-11-02 | `master/2026-11-02/s_20261102.csv`、`r08kaitei_20261102_s.pdf` |
| マスターファイル仕様説明書（本編・別紙・ファイルレイアウト） | 2026-11-12 | `master/2026-11-02/spec/` |

`master/2026-11-02/tables/` には、検索用にUTF-8・LFへ変換した全件CSVを置いています。取込ツールは変換版ではなく原本ZIPを読みます。リポジトリのルートで実行してください。

```sh
python3 -m tools.procedure_master --as-of 2026-10-22
```

登録版とZIPのSHA-256を照合し、全行の列数・形式・日付・コードの重複を検査します。`--as-of` は基準とする診療日で、公開日より後の日付は指定できません。結果は次の2本で、どちらも公式データを含むためこのフォルダ内に保存します。

- `inventory/master-index.tsv`：診療行為コードごとの区分・項番、告示等識別区分、点数識別と点数、包括対象検査、判断料の群、上限回数、準用元、基準日に使用可能か。
- `inventory/master-coverage.json`：基準日に未適用の行、この版で異動のあった行、本文の区分見出しと区分欄の突合せ。突合せには先に `python3 -m tools.fee_inventory` を実行しておきます。

列の意味と読み方の注意は[参照スキーマ](../docs/tensuhyo-schema.md#医科診療行為マスター)にまとめています。区分欄が一致しても、項・注との対応や点数の一致までは確認していません。

## 条項台帳と点数照合を再生成する

公開Leanモデルの条項IDと出典、D005・D007・`SpecimenCatalog`・D200〜D234・D238等の項目・項番・点数を出力します。Lean環境の定義を列挙し、規則リストの無名要素と有限の列挙型ごとの規則を含めます。出典を引数で受け取る補助定義は、確定した出典がない行として記録します。生成物は作業ツリーに登録せず、出力コマンドを公開します。出力はLeanのメタプログラムで値を評価して作り、モデルの定理や通常ビルドはこの評価に依存しません。

```sh
lake build
lake env lean tools/FeeLedger.lean > /tmp/sanri-lean-ledger.json
```

上のJSONは公開モデル由来です。ローカル資料との照合は、`fee-index.json` と `master-index.tsv`（版・基準日の記録は `master-coverage.json`）を同じディレクトリに配置して実行します。既存索引を再生成する場合は前節までの手順を使います。

```sh
python3 -m tools.fee_ledger
git check-ignore tensuhyo/inventory/clause-ledger.json
```

照合レポートはGit管理外の `tensuhyo/inventory/clause-ledger.json` にのみ保存します。区分別の状態、出典種別別の参照パス数、未分類一覧、区分・項番別の点数集合の一致・不一致と片側のみの行を含みます。本文の項・注の分母を取得できない区分は `null` で示します。点数比較では準用行を集計から分け、注加算を別種別として照合します。生体検査料の一部では[本文の注への対応](../docs/validation-status.md#点数差の読み方)を比較時に適用し、マスターの原行は保持します。マスターの項番だけでは検査種類・枝・9桁コードを一意に対応付けられないため、一致は比較キーごとの点数集合に限ります。[条項IDの書式](../docs/tensuhyo-schema.md#公開leanモデルの条項id)

## 検体検査の外部照合を再生成する

基準診療日は2026-10-22。登録版の診療行為マスター、電子点数表、留意事項通知PDF、登録改正PDF7資料と `inventory/` のマスター・通知・改正・検体検査索引を用意します。

```sh
python3 -m tools.audit_specimen
git check-ignore tensuhyo/inventory/specimen-external-audit.json
```

同じ作業ツリーで `lake env lean tools/FeeLedger.lean > tensuhyo/inventory/specimen-lean-ledger.json` を実行し、`python3 -m tools.audit_specimen --lean-ledger specimen-lean-ledger.json` でLean台帳を再利用できます。

`tensuhyo/inventory/specimen-reviewed-names.json` は任意のローカルレビュー入力です。配列の各要素に `division`、Lean台帳の整数 `number`、NFKC正規化と空白除去を施した名称からLean項目名への `names` を記録します。構造と点数が一致する候補を原文で確認した場合に登録します。evidence 欄には同名をキーとして資料種別、PDF頁、判明した頁内行、条項ID、正規化規則を記録します。通則の加算と通知による準用の項目同定も、区分・種別・点数を確認して登録します。同じ項の枝を明示する場合は値を `item` と `branch` のオブジェクトにします。確認済みの項番・注の表記差は `number` と `kind` も指定します。準用先の単価候補は `evidence.reference_rate` に区分、準用元欄の項番、Lean台帳の項番と項目名を保持し、準用元のコード対応とは別に出力します。多対一の対応は `evidence.projection` に記録します。この絞り込みを要するコードはファイルがなければ未確定になります。複数の測定対象または方式を一行に持つ場合は、同じ要素の `alternatives` に名称をキーとして `items`、`clause`、`pdf_page`、`projection` を記録します。候補すべての項・点数を確認し、単一のコード対応を確定できない場合も出力に候補を保持します。

出力は `tensuhyo/inventory/specimen-external-audit.json` です。対応理由、マスター・電子表の行位置、条項候補、準用の出典探索、双方向の部分照合結果を含みます。summary の理由型別集計、未対応コードと頻度の区分別内訳、背反の区分対と理由、群別判定、包括の親コード・区分別内訳を参照できます。`group_inventory` の `direct_review` に第16列の所属の両側・片側、未対応項目、包括額対応の有無を出力します。方法・菌種・一連の群には関係表の位置を出力します。公式行、名称レビュー入力と出力はローカルに保持します。[検証状況](../docs/validation-status.md#検体検査の外部照合工程3a-5)

工程3a-5eの出力の `selection_pair_presence` には群ごとの項目対・コード対の分母と欠落数、関連する背反・包括の位置、方向・単位・特例がある。`simultaneous_outside_registered_pairs` は両端対応済みで条項・単位または履歴単位が未確定の同時背反のうち、登録した項目対の外にあるものを区分対別に記録する。`direct_review.structural_amount_candidates` は包括額候補の構造欄を保持する。所定点数の一致だけでは包括額への対応を確定できない。

個別の原本確認はローカルの `inventory/3a-5e-partial-review.json`、`3a-5e-no-pair-review.json`、`3a-5e-reverse-review.json`、`3a-5e-frequency-review.json`、`3a-5e-reference-review.json` に記録した。この作業環境に保存したレビュー用の `inventory/3a-5e-review-inputs.py` から更新する場合は、照合JSONを再生成してからリポジトリのルートで `PYTHONPATH=. python3 tensuhyo/inventory/3a-5e-review-inputs.py` を実行する。レビュー入力と原典はローカルの資料である。

工程3a-5fのレポートは、3a-5eの固定分母のローカルレビューJSONを保持した状態で、上記の照合を再生成してから `python3 tensuhyo/inventory/3a-5f-review.py` で更新できます。この作業環境にあるスクリプトは、逆方向・一部収載・算定回数の再確認を `inventory/3a-5f-*-review.json` に記録します。告示項に複数の検査種類が入る場合はコード別の追加索引も記録します。公開文書の最終集計にはこの追加照合を含みます。

工程3a-5gの事例定数との照合を実行するには、前の手順で用意した索引とレビューに加え、`inventory/specimen-projection-absence.json` を用意します。このファイルは原本を確認した固定のコード対を、`d014_missing`、`pancreatic_missing`、`pneumococcus_missing`、`pertussis_missing`、`electrophoresis`、`respiratory_missing` のキーごとに二要素配列の一覧として保持します。再作成時は3a-5fの群別原本レビューで確認した前工程の18対を使い、D012(43)イは通知が列挙する検査種類に絞ります。監査はこの入力を基準日の対応済み候補集合で検査します。

```sh
lake build
lake env lean tools/FeeLedger.lean > tensuhyo/inventory/specimen-lean-ledger.json
python3 -m tools.audit_specimen --lean-ledger specimen-lean-ledger.json --check-projection
git check-ignore tensuhyo/inventory/specimen-projection-absence.json tensuhyo/inventory/specimen-projection-check.json
```

`inventory/specimen-projection-check.json` に事例ごとの一致・不一致と、固定した欠落対に関係行が見つかった件数を保存します。射影が異なる場合はコマンドが失敗します。個別のコード対応・関係行は `specimen-external-audit.json` で確認できます。公開定数の出力単体は `lake env lean tools/SpecimenProjection.lean` で確認できます。

特例のレビューでは、通常監査にも原本と既存Lean制約の対応、残る理由型が出ます。同じ告示項に別種が含まれる3行はローカルの `inventory/specimen-exception-variants.json` で、確認したコードから `tumor_reselection`、`sars_repeat`、`hbv_purpose` への対応を保持します。個別対応がないときは当該行を未判定に保持します。D004-2(7)・D011(4)ウの追加判定は `reviewed_partial_scopes` 欄にあります。工程3a-5fまでのローカル追加照合も含む件数は検証状況に記録します。[検証状況](../docs/validation-status.md#検体検査の外部照合工程3a-5)

工程3a-5hでは、3a-5fの `inventory/3a-5f-reverse-review.json` と `inventory/3a-5f-frequency-review.json` を保持します。検査種類を原本で確認した `inventory/3a-5h-variants.json` には基準日の `as_of`、`notice/D023/paragraph/25` に対象コードの配列、`notice/D006-27/paragraph/4/i` に確認した二つのコードの組の配列を記録します。告示項内のほかの検査種類を区別し、通知の検体・検査法と基準日マスターを確認した入力です。

```sh
lake env lean tools/FeeLedger.lean > tensuhyo/inventory/specimen-lean-ledger.json
python3 -m tools.audit_specimen --lean-ledger specimen-lean-ledger.json --check-projection --review-3a-5h
git check-ignore tensuhyo/inventory/3a-5h-{variants,reclassification}.json
```

`inventory/3a-5h-reclassification.json` の `before` はローカル追加照合込みの3a-5g、`after` は今回の分類、`remaining` は情報不足の理由別件数、`rows` は固定分母の行別判定です。各行にコード、表の単位・方向・特例、原本行の位置と確認した根拠を保持します。

### 工程3a-5iの追加資料と再判定

[追加資料一覧](../docs/source-register.md#工程3a-5iの追加資料)のPDFと取得一覧を `mhlw/r08/` 配下に配置します。疑義解釈その15は `clarifications/`、過去通知は `historical-notices/`、過去の施設基準告示は `historical-facility/`、基準日後の留意事項改正は `post-baseline/`、診療報酬情報提供サービスの仕様・変更資料は `information-service/`、支払基金事例は `ssk-review/` に保存します。取得日が混在する一覧ではファイル別の `downloaded_at` を記録します。

3a-5hと同じローカル入力を用意します。基準日マスターの検査・適応・方式と現行通知の列挙を手で確認し、`inventory/3a-5i-reference-inputs.json` に `as_of`（基準診療日）と `d004_2`（確認済みコードから通知の枝への辞書）を保存します。使用する通知の枝と頁は [群別レビュー](../docs/specimen-cross-division-inventory.md#工程3a-5iの追加資料による再判定) を参照してください。

```sh
python3 -m tools.r08_inventory
python3 -m tools.specimen_backlog
python3 -m tools.audit_specimen --lean-ledger specimen-lean-ledger.json --check-projection --review-3a-5h
python3 -m tools.specimen_reclassification
git check-ignore tensuhyo/mhlw/r08/{clarifications,historical-notices,historical-facility,post-baseline,information-service,ssk-review}/sources.json
git check-ignore tensuhyo/inventory/3a-5i-{reference-inputs,reclassification}.json
```

索引は疑義解釈を追加します。再判定は参考PDFのハッシュ・サイズと報告の基準日・資料版を検査し、`inventory/3a-5i-reclassification.json` に追加のコード対応、確認した枝・発出文書・頁、3a-5hからの増減と残件の理由を出力します。標準監査の属性・群・事例射影は元の分母で再現できます。

## 残尿測定の限定的なCSV照合

リポジトリのルートから実行します。対象コード・診療日・本文の共有上限と出典は、呼出元が確認して明示する入力です。スクリプト自身が本文やコード対応を公的資料から証明するわけではありません。

```sh
PYTHONDONTWRITEBYTECODE=1 python3 tools/audit_residual_urine.py \
  --ultrasound-code 160170310 \
  --catheter-code 160186710 \
  --as-of 2026-10-22 \
  --text-monthly-limit 2 \
  --text-reference '令和8年医科点数表 D216-2 注・PDF198頁; コード対応は公式資料台帳参照'
```

既定の報告先はローカルの `tensuhyo/audits/residual-urine.json` です。対象の回数・背反制約だけを取り出した射影について履歴を比較し、特例や時間単位等を解釈できない場合は未解決又はエラーを返します。この結果から、実際の算定可能性やマスター全体の誤りは結論しません。

## ライセンス・利用条件

提供元の[利用条件](https://www.hpdx.or.jp/riyo.html)には、文書・画像等の無断使用・転載の禁止が明記されています。本プロジェクトでは再配布の許諾を確認できていないため、原本ZIP・PDF・CSVだけでなく、文字コード変換版・正規化JSON・公式データの抜粋Lean等もローカルに留め、公開リポジトリや配布物には含めません。

これらの資料・データはSanriのGPLv3の適用対象外で、権利は各権利者に帰属します。GPLv3の対象外と明記することや文字コード等を変換することは、再配布の許諾を意味しません。

### 追加資料の登録と索引の再生成

令和8年度の疑義解釈・訂正・施設基準は厚生労働省の改定ページ、一部改正通知の写しは関東信越厚生局の通知一覧を参照します。[公式資料台帳](../docs/source-register.md)

`mhlw/r08/` 配下の `clarifications/`、`corrections/`、`facility/`、`amendments/` にPDFと取得元別の `sources.json` を保存します。取得一覧は `source_page`、`downloaded_at`、`downloads` を持ち、各行に `path`、`url`、`title`、`issued_on`、`bytes`、`sha256` を記録します。版を追加するときは資料台帳に出所・発出日・適用日を記録し、ファイル名とSHA-256を `tools/pdf_sources.py` に登録してください。索引の生成時に固定版のハッシュとサイズを検査します。作業ディレクトリはリポジトリのルートです。

```sh
python3 -m tools.fee_inventory
python3 -m tools.notice_inventory
python3 -m tools.procedure_master --as-of 2026-10-22
python3 -m tools.fee_ledger
python3 -m tools.r08_inventory
python3 -m tools.specimen_backlog
git check-ignore tensuhyo/mhlw/r08/{clarifications,corrections,facility,amendments}/sources.json
git check-ignore tensuhyo/inventory/{notice-revisions,notice-impact,clarification-index,facility-index,specimen-backlog}.json
```

`inventory/` に医科通知の改正・訂正位置と比較根拠を含む `notice-revisions.json`、条項台帳・準用コードとの照合を含む `notice-impact.json`、問別の `clarification-index.json`、頁数と見出し候補の `facility-index.json` を出力します。改正に新旧対照表がある場合は該当区分の見出し位置も記録し、段落の抽出には本文の改正文を用います。訂正資料の変更履歴は挿入・取消が同じテキスト層に出る箇所があり、未確定を記録します。施設基準の見出し候補はPDF上の物理頁で、告示の縦書きと通知内の階層・帳票境界はレビューが必要です。

`specimen-backlog.json` の `clarification_questions` は、基準日以前に発出された索引の医科関連の問で当該区分が明示される件数です。対象の置換を識別できた訂正前の問は除きます。索引がない場合は `null` を出力します。件数は明示区分の機械抽出範囲を表します。


改正・訂正索引があれば、`draft_fee` の `review.json` に `notice_revisions` を、同じフォルダに `revisions.txt` を出力します。登録版の抜き出しと併せて、適用済み指示、基準日後に適用される指示、訂正PDFの該当位置を確認できます。索引未生成時は索引なしと表示します。「取得済み資料の範囲では該当なし」は索引での確認結果です。

`specimen-backlog.json` の `notice_paragraph_records` は基準日の段落を `baseline`（登録版のまま）、`amended`（変更）、`added`（新設）、`deleted`（削除）で記録します。変更・新設の抽出行は `effective_records` で出典を追えます。差分の位置が曖昧な場合は要確認になります。11月適用分は `future_notice_amendments`、訂正箇所の画像確認結果は `specimen_corrections` にあります。通知参照IDの照合報告では、登録版に加えて、用いた改正文書・適用日と照合できた新設・差替え段落および枝を `matched_from_amendments` に示します。物理頁・抽出行は `effective_records` から確認できます。改正を含む段落の枝の分母は確認待ちです。

### 工程3a-5jの包括・算定回数・同月背反の再判定

3a-5iと同じ版のローカル資料を配置し、`inventory/3a-5i-reclassification.json` を再生成します。登録PDFと基準日マスターを行別に確認した結果を `inventory/3a-5j-source-inputs.json` に保存します。[確認した条項と判定](../docs/specimen-cross-division-inventory.md#工程3a-5jの包括算定回数同月背反の再判定)

入力の最上位には前工程と同じ `as_of`、`master_source`、`table_source` と、表別の配列を持つ `findings` を置きます。配列のキーは `inclusion`（50行）、`frequency`（15行）、`exclusion_month`（17組）です。

- 各行に `codes`、`unit`、`limit`、`direction`、`special` を前工程から引き継ぎます。`position` は包括では補助表行・列・包括表行の順の配列、回数と背反では前工程の `lines` です。
- `master` は端点順の配列です。各端点に `division`、`item`、`name`、`point_kind`、`points`、`reference_division`、`reference_item` を基準日マスターから記録します。
- `clauses` に確認条項、`pdf_pages` に資料別の物理頁、`reason` に判断理由を記録します。`source_scope` は「該当」「明記範囲外」「不明」です。`target_confirmed`、`unit_confirmed`、`direction_confirmed` はその行の射影で確認した範囲を真偽値で記録します。三つとも真で原本の対象に該当し、特例のない行で、`projection` の「一致」「表現の差」「未形式化」を採用します。保留は `projection` を `null` とし、不足した条件を理由に記録します。

```sh
python3 -m tools.audit_specimen --lean-ledger specimen-lean-ledger.json --check-projection --review-3a-5j
git check-ignore tensuhyo/inventory/3a-5j-{source-inputs,reclassification}.json
```

`inventory/3a-5j-reclassification.json` に固定分母の `before`、再判定後の `after`、増減の `delta`、残件理由の `remaining`、根拠付きの `rows` を保存します。同時背反の行は前工程の報告から引き継ぎます。

### 工程3a-5kの同時背反の再判定

3a-5jと同じ版を使用します。ローカルの `inventory/3a-5k-source-inputs.json` は同じ最上位キーを持ち、`findings.exclusion_simultaneous` に3a-5jの指定理由に該当する78組を記録します。3a-5jと同じ行位置・表属性・マスター・根拠の欄に加え、以下を保存します。[条項別レビュー](../docs/specimen-cross-division-inventory.md#工程3a-5kの同時背反78組の再判定)

- `clauses`・`lean_candidates` は前工程の候補を写します。`endpoint_review` には端点順の項・検査種類とLean項目、`clause_review` には各条項の両端への該当、物理頁と頁内の抽出行、発動文言・効果・履歴単位を記録します。補足条項も `clause_review` に保存できます。
- `table_review`・`lean_review` には表と通知・Leanの対応を記録します。`unit_confirmed` は比較に使う射影の単位差まで確認した場合に真とし、通知と表の時間幅の一致は要求しません。
- `projection` は「表現の差」「未形式化」「Lean側の形式化の誤りの疑い」「資料間の不一致の疑い」、又は保留の `null` です。未形式化には両端の対象確認が必要です。不一致の疑いは `conflict` に具体的な方向や対象の差を記録します。

```sh
sha256sum tensuhyo/inventory/3a-5{h,i,j}-reclassification.json > /tmp/sanri-prior.sha256
python3 -m tools.specimen_reclassification
python3 -m tools.audit_specimen --lean-ledger specimen-lean-ledger.json --check-projection --review-3a-5h --review-3a-5j --review-3a-5k
sha256sum -c /tmp/sanri-prior.sha256
git check-ignore tensuhyo/inventory/3a-5k-{source-inputs,reclassification}.json
```

`inventory/3a-5k-reclassification.json` の `before` は3a-5jの集計、`delta` は今回の増減です。報告は確認範囲外の行を前工程から引き継ぎます。

### 工程3a-5lの準用関連の同時背反の再判定

3a-5kと同じ版を使用します。 `inventory/3a-5l-source-inputs.json` は3a-5kと同じ行形式で、同時背反の「準用の由来・項目未確定」に該当する33組を記録します。 `clauses` は前工程の候補配列を写します。候補が空でも、実際に確認した条項・頁・発動文言・方向と対象への該当は `clause_review` に記録します。 `endpoint_review` には検体、告示の項内の検査種類、由来条項と準用先、既存Lean項目と未確定事項を記録します。[群別判定](../docs/specimen-cross-division-inventory.md#工程3a-5lの準用関連の同時背反33組の再判定)

入力の `references` には新たに確認したコード別の原本の条項・文書・頁、Lean項目、適用条件と基準日マスターを記録します。 `source_search` には探索した原本の範囲と残件を記録します。出力の `code_correspondence` は3a-5iで確認した対応を含む前後の集計です。 `before` は3a-5kの集計です。全表の行を引き継ぎ、 `source_review` は対象の33組に追加します。

```sh
sha256sum tensuhyo/inventory/3a-5{h,i,j,k}-reclassification.json > /tmp/sanri-3a-5l-prior.sha256
python3 -m tools.specimen_reclassification
python3 -m tools.audit_specimen --lean-ledger specimen-lean-ledger.json --check-projection --review-3a-5h --review-3a-5j --review-3a-5k --review-3a-5l
sha256sum -c /tmp/sanri-3a-5l-prior.sha256
git check-ignore tensuhyo/inventory/3a-5l-{source-inputs,reclassification}.json
```

### 工程3a-5mの同時背反の再判定

3a-5lと同じ版を使用します。3a-5lの同時背反で情報不足かつ `source_review` のない行を、3a-5iの行と照合して対象にします。 `inventory/3a-5m-source-inputs.json` を3a-5lと同じ行形式で用意し、候補配列は前工程から写します。実際に確認した条項・頁・発動と方向は `clause_review`、検体・告示項・既存Lean項目は `endpoint_review` に記録します。 `source_search` に原本の確認範囲を記録します。出力の `before` は3a-5lの集計で、対象行だけに今回の `source_review` を追加します。[条項別判定](../docs/specimen-cross-division-inventory.md#工程3a-5mの同時背反の残り13組の再判定)

```sh
sha256sum tensuhyo/inventory/3a-5{h,i,j,k,l}-reclassification.json > /tmp/sanri-3a-5m-prior.sha256
python3 -m tools.specimen_reclassification
python3 -m tools.audit_specimen --lean-ledger specimen-lean-ledger.json --check-projection --review-3a-5h --review-3a-5j --review-3a-5k --review-3a-5l --review-3a-5m
sha256sum -c /tmp/sanri-3a-5m-prior.sha256
git check-ignore tensuhyo/inventory/3a-5m-{source-inputs,reclassification}.json
```

### 工程3a-5nの追加資料による再判定

2026-12-09の取得一覧 `inventory/3a-5n-downloads.json` と取得済み58ファイルを、一覧の相対パスどおりに配置します。基準診療日2026-10-22の比較には10月13日版を使い、12月1日版は来歴に使います。登録コマンドは固定ハッシュを検査し、取得元別の `sources.json` と12月版のLF変換ファイルを再生成します。PDFにはローカルのPopplerを使います。追加のPythonパッケージは不要です。[資料の取得元と確認範囲](../docs/source-register.md#工程3a-5nの追加資料)

```sh
sha256sum tensuhyo/inventory/3a-5{h,i,j,k,l,m}-reclassification.json > /tmp/sanri-3a-5n-prior.sha256
python3 -m tools.specimen_supplement --register
python3 -m tools.audit_specimen --review-3a-5n
sha256sum -c /tmp/sanri-3a-5n-prior.sha256
git check-ignore tensuhyo/inventory/3a-5n-{source-inputs,reclassification}.json
```

`inventory/3a-5n-source-inputs.json` は3a-5mの94件を原本行位置・コード・表属性で固定します。コード順の関連事例は `provider_by_code`、点検IDの参照行は `condition_rows_by_case` に保存します。各行の `candidate_cases` は観点とコードで抽出した候補、`applicable_checks` はチェック内容と両端の役割を確認した事例です。`check_reviews` に提供元の判断と原文の確認、`lineage` に前後の原本行・更新リストの位置と年月日を保存します。`inventory/3a-5n-reclassification.json` には前後の分類、増減、行別判定と下位状態の集計を保存します。両JSONと原本・変換CSVはGit管理外です。

### 工程3a-4zと3a-5oの通則8

登録告示・通知からD001、D003、D008、D009、D012〜D015の照合箇所を確認します。候補抽出は `SpecimenCatalog.lean` の方式語を対象にし、結果を `inventory/3a-4z-catalog-candidates.json` に保存します。同定根拠、無印の枝や方式併記の扱いは族別の記録を参照してください。[確認範囲](../docs/specimen-cross-division-inventory.md#工程3a-4z)

```sh
python3 -m tools.specimen_general8_inventory
sha256sum tensuhyo/inventory/3a-5{h,i,j,k,l,m,n}-reclassification.json > /tmp/sanri-3a-5o-prior.sha256
lake build
python3 -m tools.audit_specimen --review-3a-5o
sha256sum -c /tmp/sanri-3a-5o-prior.sha256
git check-ignore tensuhyo/inventory/3a-5o-{source-inputs,reclassification}.json
```

3a-5nの再分類JSON、10月13日版の登録ZIPとLF変換版を使います。 `3a-5o-source-inputs.json` は4組の行位置と端点、正逆原行、表属性、原本・公開チェックの確認、Leanの方式群への対応を保持します。 `3a-5o-reclassification.json` に前後の全表集計と行別判定を保存します。Leanから評価した群の方式と登録表を照合し、両採用の排除を証明する定理を参照します。検体・時間単位の意味の同値性、コード対応とパーサーの正しさの証明は別の課題です。[再判定](../docs/specimen-cross-division-inventory.md#工程3a-5oの通則8の再判定)
