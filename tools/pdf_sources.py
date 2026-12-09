"""ローカルPDFと索引の登録版。"""

import json
from pathlib import Path

LOCAL = Path(__file__).resolve().parents[1] / "tensuhyo"
R08_AS_OF = "2026-10-22"
PRIMARY_SOURCE = {
    "id": "令和8年厚生労働省告示第69号・別表第一",
    "edition": "令和8年度改定・2026-10-22取得版",
    "url": "https://www.mhlw.go.jp/content/12400000/001686842.pdf",
    "sha256": "1b72d3cc1d0006f0e8f91afd2c3a49f21272e3ba376b8d24a6dffda63092e2d6",
}


NOTICE_PDF = LOCAL / "mhlw/r08/ika-notification-20261007.pdf"
NOTICE_SOURCE = {
    "id": "保医発0305第6号・別添1",
    "edition": "令和8年度改定・2026-10-07訂正後",
    "url": "https://www.mhlw.go.jp/content/12400000/001757385.pdf",
    "sha256": "148e4b6d323e2697af8724bf5bf0bb504b39d1dce4e055195e5dddd79672f697",
}


def require_source(actual: dict, registered: dict) -> None:
    if any(actual.get(key) != value for key, value in registered.items()):
        raise ValueError(f"索引が登録版と異なります: {registered['id']}")


# 2026-11-26取得の固定版。掲載情報と取得時刻はローカルのsources.jsonに保持。
R08_DOWNLOADS = {
    "amendments": {
        "amendment-20260430-0430-4.pdf": "35b0043ff187d08d8c77064d40195b7b3b4af43d4d418e28aa373325e0463927",
        "amendment-20260430-replacement-20260518.pdf": "e9f7cf07e0af05b59d12bdfc2b5325acf08c38ebcff1469bf45d1b71bedc8e9c",
        "amendment-20260529-0529-2.pdf": "00656838b738469ce2ed70601edb14d6e870cab516cff71dbc4b4575a77b4671",
        "amendment-20260630-0630-7.pdf": "0db1d9fc2e5572d332d0dbfdbaf660c49d213d38e91cf282e79f2dbd7a9ee9e1",
        "amendment-20260831-0831-1.pdf": "86eee8f6070347a0db72e0a529a9eed14b5cc21dec01612162bd06ddbf559cfa",
        "amendment-20260930-0930-2.pdf": "91599201a11cee5ca00f8664d126805421aaf6d99cdd1962e217718990308340",
        "amendment-20261030-1030-1.pdf": "1d60fb6c68dc0d77d609157fcdd57f53b55995801500d95bb479e3bedb79a308"
    },
    "clarifications": {
        "clarification-02-20260401.pdf": "ed77a81ff3e54688d3ea37ed9aa85672947838098c615b0e4b1825df0c65a554",
        "clarification-02-correction-20260409.pdf": "d4d07a6030a07d5d7c1887a6345dbb84fada9108a1990f5c06985afe6f778f3c",
        "clarification-03-20260420.pdf": "31591dcee239595ba43f1204cd6a00cd496c526a35d72c55be171ef737345488",
        "clarification-04-20260421.pdf": "02cdb6c907fe2b5796be8743935f179e43132490ff3a29e98a721ad065b48b38",
        "clarification-05-20260508.pdf": "cb7f2aff443a968dee6f34e475159e41b545321b055299441ddfd58861ca933f",
        "clarification-06-20260522.pdf": "d764d0d136d4e28352c99b111a9f8693f62c2469596e0916566e1e2927e62878",
        "clarification-07-20260529.pdf": "8817d6edc3df63b14bca0e6e3617da406dfd236676df1273d61056c65b383fb1",
        "clarification-08-20260617.pdf": "99a020fd31e75523f32514349ae44cd9df6f72fb68ffc95c2fb773bce46a881f",
        "clarification-09-20260626.pdf": "d9f6beb0859af9d17fa25cffc441e5e331917cfb3c0cfec696ff7c7301c5c190",
        "clarification-10-20260717.pdf": "747d2b64080c56ed9e153b9dfc9ed298e48bc15142d2c6bd834c248dbbd4b86f",
        "clarification-11-20260730.pdf": "c53a6fa2ae0749928a954e2ef7034318ab6442562f8b9ec6b5c24a488f933823",
        "clarification-12-20260902.pdf": "3a7fc8710cbe7e8473b79d2aba9c0738f31dbabfd3c809eadb64020793cc7026",
        "clarification-13-20260925.pdf": "0abbdc8253627b61aefd373fb675efb9f6b8a5bb81339de83e52a3fcdf2b0b5c",
        "clarification-14-20261028.pdf": "b9f58794d536ee00fabe46dadc58ce2cb7d54d671f44e0dc6a603c3555b688a9",
        "clarification-15-20261130.pdf": "c64ffb16114477c76ad5bc14c97eb4747e2755e30a12967678d8950cd1ffa253"
    },
    "corrections": {
        "correction-20260402.pdf": "57316f9df0d0c889b5bc57c04fbd99e1ab6fb7091c2e5a79c4f3a54b48f022d2",
        "correction-20260501.pdf": "886f21c87c8bf2357473454548cf88b397b920ea5b5f5fc54a779229702b8294",
        "correction-20260529.pdf": "a7420c7940317ca02ad17ccec52c93493e355ce444fbac728d9b881ca9f5a60d",
        "correction-20260619.pdf": "4b150751fdf9a53ea4efd70f6156cfc1096a290a37022648de7908e4567a97e3",
        "correction-20260730.pdf": "2681ff7383277541826a20bf3bbf16e54dbe844adf22e4c630138ddf02cfaf2c",
        "correction-20261007.pdf": "c6537fe103732b10547dbfbe2e8870d7096caac13995f62d6f5969fddc0c7127"
    },
    "facility": {
        "kihon-kokuji-70.pdf": "84986b79ab50475f4e7d5b18c373de3c1e2ded561d52d6e8d127002ff96bbeaa",
        "kihon-notification-0305-7.pdf": "9b63d170312634c1a855e5173c0ec9832505cd1870cdf22e3f43994a975012c8",
        "tokkei-kokuji-71.pdf": "905c0781f26fae561f513d4017ea6a3e6a928726cdd1a16d4833665c14f79852",
        "tokkei-notification-0305-8.pdf": "81303bed9600cf81681bbd44a72e1b7a9c8cd3b78e7baa26618be766622dc9ba"
    }
}
# 3a-5iの参考資料。現行通知の改正・訂正索引へは投入しない。
R08_SUPPLEMENTARY_DOWNLOADS = {
    "ssk-review": {
        "atukai-28-070930.pdf": "7a76526f47a3d0528d92900f2642020aa24c813d112c3f783f8911385076ccdb",
    },
    "post-baseline": {
        "amendment-20261130-1130-1.pdf": "4fc0e902b4c6f065b87877f9d8c2f5efd3cde073e3ecf8d33886002039d53cfd",
    },
    "historical-facility": {
        "tokkei-r02.pdf": "89ef890ea19cb4e3feac5348b0aa094084fda2b59f46e62f3d36ee4d31f19dc9",
    },
    "historical-notices": {
        "amendment-r06-20240430-0430-1.pdf": "541e65d801f77b87c521a120c40807c38209641169a405f7a69e1202082af01e",
        "kensa-20260227.pdf": "71133004e927a965c8d6350fbb15921c1daac22db91f50311b822007a5a5c464",
        "kensa-20260130.pdf": "180e63a971961735d6fd61c8e664852529362a21c9b8555e5408084a2ea6d240",
        "kensa-20251226.pdf": "10315e4c7c9317cef12c89e476423d1955c1afa7b39a8ab1ff267ace8b2c89f0",
        "kensa-20251128.pdf": "087046def7762b25d8a63489f6b8efc054a0aeb10daf79652bf704f48bdd44b8",
        "kensa-20251031.pdf": "df99c4c6fd0ef250cfcc312305d5b0fb4d4bf3ebc5a1ecfe4285afd54387131d",
    },
    "information-service": {
        "R08bt1_1_kiroku.pdf": "2be242bae6b687642697aa4d419d2e300fc4189f5861858acb37ec881e6128f1",
        "R08bt2_1_hyoujun.pdf": "f94408afe0923a475036e6334c9c2943b30aca6723b0da9adb5bcfeeb52a74e6",
        "smente261013.pdf": "fad36ec9915be52bfd2f0aae85ee8d9f8431e091de6e67ffac8a0d5d2aba598b",
    },
}

CLARIFICATION_01_SHA256 = "92ed2030276dae81a92d7be936de1d46ba2e77fa9acf568b5089d3ebe56af200"


def read_downloads(group: str) -> list[dict]:
    """取得時の掲載情報を読み、固定登録したPDFの一覧と照合する。"""
    directory = LOCAL / "mhlw/r08" / group
    manifest = directory / "sources.json"
    if manifest.resolve() != manifest:
        raise ValueError(f"登録先にシンボリックリンクがあります: {group}")
    listing = json.loads(manifest.read_text(encoding="utf-8"))
    downloads = [row for row in listing["downloads"]
                 if row["path"] not in SPECIMEN_3A_5N_DOWNLOADS.get(f"mhlw/r08/{group}", {})]
    registered = (R08_DOWNLOADS | R08_SUPPLEMENTARY_DOWNLOADS)[group]
    if (len(downloads) != len(registered)
            or {row["path"]: row["sha256"] for row in downloads} != registered):
        raise ValueError(f"取得一覧が登録版と異なります: {group}")
    return [{**row, "source_page": row.get("source_page", listing["source_page"]),
             "downloaded_at": row.get("downloaded_at", listing["downloaded_at"]),
             "discovery": "listed_on_source_page", "acquisition": "downloaded",
             "content_at_registration": "unreviewed", "formalization_this_round": "not_started"}
            for row in downloads]


# 工程3a-5n、2026-12-09取得の固定資料。
SPECIMEN_3A_5N_DOWNLOADS = {
    "hpdx/computer-check/2026-10-30": {
        "20261030_CC_JIREI_HONBUTENKENJOUKEN.zip": "ccb040c9b87b700d9c3a9c7a8b23e5a466eda19bb8945465f733c31f59c378e2",
        "20261030_CC_JIRE_CHECKMASTA.zip": "2d9166e128d48e51c3fe98afe1f683696cc808be73a2111bbcbe9f6833626716",
        "20261030_CC_SIYO_CHECKMASTA.pdf": "db814b3167c1dcfd2e45de53c6958b882e2e4038b8c95f3d8eb5897dc1386766",
        "20261030_CC_SIYO_HONBUTENKENJOUKEN.zip": "3f2e5d7a1ed30e761c42fb32ee69a7b0d2be6044cbfa81425762a2d98798ca35",
        "cc_jirei_koushin_20261030.pdf": "039cd6372594d0676fe0098182649721aec3ecb47de3188da03f7885d6873091",
        "cc_siyo_koushin_20261030.pdf": "bac6b69f2ef61381f0b4335e76c755873e932b03b7c20ecdc7a08502692b7fce",
    },
    "hpdx/review-cases": {
        "atukai_jirei_all_ichiran.xlsx": "a7c7f7cb95a1371d6eb6679e4d4d98ca65729860036e967895a0bd5b356d70ef",
        "atukai_jirei_all_koumoku.pdf": "511801a7637b01689a5e98798b254f6f1ea6679cdd15ff4a4d91ab69e9a5ca3b",
    },
    "ika/2026-12-01": {
        "tensuhyo_01.pdf": "6fcb3c132b5d1b92f6ab6b1bca53a712caea8e5ab8b57a043a77c48053b1e1f6",
        "tensuhyo_02.zip": "5b17c4654b3d3b61239e431b5ed03b6b850a61a2f0f8cfa0ba67684e83e2f5aa",
    },
    "ika/update-lists": {
        "i_kaiteinaiyo_20260306.zip": "93e7696cc37ac351abc015909a6b39d89954eece91dfc8f0a2c8e72557b18f5c",
        "i_kaiteinaiyo_20260318.zip": "fddebdc0a46046434517d7e4242952d919acfdb7e9789fda32090cee29b90e72",
        "i_kaiteinaiyo_20260326.zip": "93b2b47fb850cdc031b75bcca998680071b79928761ff01027a68556c6da3b00",
        "i_kaiteinaiyo_20260401.zip": "072308df414fcd471c2093fe988387d37d24a716b1c8dfbd8fabc9a0918e4dcb",
        "i_kaiteinaiyo_20260410.zip": "74d433762db933f058e89f27447722ba57ab18e54f73355077004d147eaa675c",
        "i_kaiteinaiyo_20260417.zip": "ce2e46042f5b43b38343f444ed5819302df75dedff050a2ac75e77c25be31a1a",
        "i_kaiteinaiyo_20260501.zip": "7a0bd51cccf45e4e1f448b3eb8931888b8680403962f2531568480d67cddceb8",
        "i_kaiteinaiyo_20260601.zip": "6642b27055de2ce6f91b6e6f1629b3b94398c11ded73613c2e27b584936a5a3d",
        "i_kaiteinaiyo_20260619.zip": "401ae3690f52eb1ca0a997b4398fdaeed0ad5b87bc345512df20c076ada4db6c",
        "i_kaiteinaiyo_20260701.zip": "e2d3c2f23a66a8f190cbb6c3e103605e41b891e61d550295e155360d669b0688",
        "i_kaiteinaiyo_20260724.zip": "795b9e7ad8365084820c11662eae60df78b05494ccc8be53844e4c506c81ded7",
        "i_kaiteinaiyo_20260731.zip": "07fa44b224db77449f8456cf6b7b5b54863dfc3279684d4f7bbcd82bd5b11d50",
        "i_kaiteinaiyo_20260901.zip": "83131c8b92e0bef5e2ebddef27bfcc155965d88bc4a2dd9e28ba4ca5fceb8793",
        "i_kaiteinaiyo_20261001.zip": "ccf04ca824a6ed6add163862f9f996b256f245169f6176f35ffe66377e307486",
        "i_kaiteinaiyo_20261013.zip": "98f4e79e79b68ff3fcd75f1e3ad20ed07f14280baf1bb6e83dc6d68c731d455c",
        "i_kaiteinaiyo_20261102.zip": "a042739cb4c6964a8baa4474258aef65afac86f848a0f40c6ca37f30f9539348",
        "i_kaiteinaiyo_20261201.zip": "6480e405bd6952d2071c7785992928a0ee7ea9464bd5f2aceaed02d3160e2f26",
    },
    "mhlw/r06/clarifications": {
        "r06-clarification-01-20240328.pdf": "e9f720d206e234e393a0834ee9b4ea3db3182539b6ccf1bc81dec5d4f8006695",
        "r06-clarification-02-20240412.pdf": "4221c46abe2c61c4d1f2d5c6ac0b23c64c8eb0aa4870c2dfcb0b1a4900482167",
        "r06-clarification-03-20240426.pdf": "44dac9a31d0959a4444bf8f6ee4dcdf18dd7c7b1d512fbda91cb140c83803b1f",
        "r06-clarification-04-20240510.pdf": "0c6d53ffce1a52c544de964e3d386d1403e703a274521b940c84a09d3850439c",
        "r06-clarification-05-20240517.pdf": "dc7be5cc3468667e27d57af2d265a1c0fbeae61ea3598d1ea214d77bb5f2b5e8",
        "r06-clarification-06-20240530.pdf": "4824fc884970caa8ca412b6a84384b1134e40b058b808c7e87086c02fd99183a",
        "r06-clarification-07-20240531.pdf": "774f33e4f70b49fa2ebb53f5f5838ed46ec778e5ae9cf162231a5afa4ec5583b",
        "r06-clarification-08-20240618.pdf": "58478ac10a95bff7b0f68d5f62a72aae236b7cf0430fae7a4a4f98dc454fa83e",
        "r06-clarification-09-20240620.pdf": "1a305cdb90149ed9b09dddf91140e8bd80033ac5df952fb2e5a5785d32c9ee94",
        "r06-clarification-10-20240711.pdf": "23dd48195fd9c7f23ed175fa66b0b6f2b1c371b13f3e81f30bacf4eb7a548c2d",
        "r06-clarification-11-20240829.pdf": "feb4d91df2078a6d6f19b3e8bb2a0fffbc1675e63fc70460d6be2c02b01356ee",
        "r06-clarification-12-20240927.pdf": "bceaa3b312da097cd61ceb0244d4163c5c80c765e44200f7f6a82f0f4679b34f",
        "r06-clarification-13-20241028.pdf": "d7735a577e3b2bf193927f652abb92b5eacee9192116513c05650cd8cc7c3f92",
        "r06-clarification-14-20241105.pdf": "3194573cde6f74374d00261ef8117f37029d5936b4f903b6dbc46e6556424c54",
        "r06-clarification-15-20241126.pdf": "70703cd62a3288616b3b35e6e4ea9aa81a06dc4608829fa68c654c05c44cf84c",
        "r06-clarification-16-20241206.pdf": "07ebd5ae02a508df9ddd95dd267776f4fb02b0a9084a099b6943d925d69c4c84",
        "r06-clarification-17-20241218.pdf": "708a5c1c5dc06ebed7c8ac4556ae263c43c902230cdbb3b68811876035ec23c4",
        "r06-clarification-18-20250116.pdf": "81423baf61439ed623ca505f9bd7e5a6fbda3b0fc71d668e26d8cb535427e220",
        "r06-clarification-19-20250130.pdf": "a9f8bb009d9a883c7df4db7c2a47a8b7ec8327759ca55d118aec5dcfc338ff4e",
        "r06-clarification-20-20250226.pdf": "a14d8a1c72f942dc1e4be36dd1814a637e268b8e5487c8c5de5aaab795f25711",
        "r06-clarification-21-20250318.pdf": "0623c942219abd96d2c9244073f7e2d8eeaaa8b771fb295514ec527bb2f53b96",
        "r06-clarification-22-20250324.pdf": "8b602c009e533a0de0b03b5cd00930df655c9e71f09e49807e75cb42d6d06464",
        "r06-clarification-23-20250409.pdf": "dcddd42e43ebb4b7cebe4f02c5167248294df81ad8a38442ff1d147f96d77eb8",
        "r06-clarification-24-20250425.pdf": "93db3ade139caff3a0d57d871c05f67950d4f80fba6416b8d685057c2aed1bea",
        "r06-clarification-25-20250519.pdf": "2410815adfbea7b0c7228d3eb50562c5f808c6af3b683a1989020ca00713dbcb",
        "r06-clarification-26-20250520.pdf": "24bf149846827921d0fa1600e5bd7ad7c6cdb7a084f54a8cada0492ec37dc507",
        "r06-clarification-27-20250529.pdf": "aba76e5bcaf11b025047af3f91c3d954e152c20cfe033ac15683cb59d1b29a21",
        "r06-clarification-28-20250806.pdf": "2b180094e719f5402ca39ef53f5694fcb0a5027c32a42bbd9f5b70747376fa35",
        "r06-clarification-29-20250916.pdf": "ac947eb24a8f358b7a1037c4e1a29703eb55d66532bcf9f29764153245c9bdd8",
        "r06-clarification-30-20251020.pdf": "6526951565b926d6cfc52d16d158a5b4fbaa5799c203fc0d4ec0d4fdb43af3ad",
    },
    "mhlw/r08/corrections": {
        "correction-20261202.pdf": "46e08ead20ffef358bbd3321c81f5969a5805267b1453c930477835ee70fb01f",
    },
}
