#!/usr/bin/env python3
"""Prepared local G14 audit-only continuation; Root alone activates.
Restore64 accepted providers without rebuilding/replaying them.
Reuse the exact prior G14 compiled/replayed object and run only its repaired audit.
Then compile, replay and fully audit the nine previously unattempted targets.
All original failures, successful receipts and custody qualifications are retained.
No network, workflow dispatch, toolchain installation or accepted-stage repetition.
"""
import argparse
import datetime
import hashlib
import json
import os
import pathlib
import platform
import re
import resource
import shutil
import signal
import subprocess
import tempfile
import time

EXPECTED_REPOSITORY = "taco-jpg/p196-algorithm"
EXPECTED_TARGETS = [
    ("P196.Direct196Nongrowth.Earlier000Terminal100HighFourteenExcluded", "023d654372d71b2a90dcba1a1b1145469569c375", "bd3a5b5fbbbad4178ea7606e2c0690b79d4ebe98"),
    ("P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive", "d3dfd36b751fb4d4fb334fc6d949b13903dcd41b", "b1a90d897e03b6a4821588778159c0e93e8fa2b7"),
    ("P196.Direct196Nongrowth.Earlier000FifteenFifth", "3ebd9e088e3c10c0c20013c4907166ee01e425da", "e8a959a6605f9d467950529f13ad66e7f6f53218"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100FifteenFifth", "24b7b91b8edd3bf70d92471a647caad46d3fa7ec", "c7da6bcb142b3cde64ce9dbc78e8dba23b9a101c"),
    ("P196.Direct196Nongrowth.Earlier000HighSixteenFifthScalar", "697c44ee5718affeac407da9cc170b3f1b3a51ba", "3e9d70164e28055ff16121cf0a29b6735a779bb2"),
    ("P196.Direct196Nongrowth.Earlier000HighSixteenFifthPhysical", "0dddac6cc4a5f66e60cfe720d7df65419d9066bf", "81dac5012c334b4e463f5f54c097f01a5201ac27"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100HighSixteenFifth", "75a57736dbf2268967a27da56539f199837ef6fc", "5df4e4e4019560e63e6f91dc4475659d395d735d"),
    ("P196.Direct196Nongrowth.Earlier000TwelveFifthSixScalar", "706a316fdbdb32edfc7125e0f62b861eb8545830", "62609d4c30407cf6270fed64828ae72e2de031aa"),
    ("P196.Direct196Nongrowth.Earlier000TwelveFifthSixPhysical", "d6ad739e1b43a9308598915d40ee0827730d72c3", "77e979c72f24358a24aefd7806a3466623ddba2c"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100TwelveFifthAncestors", "572077bceb9b97afa98b0df814b87e7af9119141", "5712801ac1d9b58f2923b68fce1ad430246d15b1"),
]
EXPECTED_PENDING_GIT_COPIES = []
EXPECTED_PROVIDERS = [
    ("P196.Foundations.LychrelDigitSums", "8a865176625283648a8a20dd2411ed77670eb0a2", "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4", "accepted_artifact"),
    ("P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction", "bddb63494cb05566e4013ecc37bb0ad00c35c7d6", "d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000OneSixFourIncoming", "946becb8c671ab35f0638aba7849dfdbdffbac8f", "0d25bbda04be363dc91284a5226ebdfb47484097811583283dc032dafd4302ca", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming", "d7a6e65390554fa0c9570c724320399ecabaf276", "00955e12c3562add5753eb25cf8f2dcffd9463ba36a8d797440f7a08e05fa401", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000OneSixFourActual196", "066b201f91baf1bd4a2b16d8208ce4440ab515b5", "c59e55b2a94db1c845ccc4f117bec4813b71e2bc5164708fcb981df8708c4abb", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000OneSixFourFourth", "2a116bd2160518e8f584bdc4ad69204a6c7c3101", "644da2344081ee4f3213386b36dd86108792355d476fafd3ee3fac2312a7fe15", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000ModularPhysicalWitness", "f14910f9d9a6df758a5445052f4fb5a0a6c031ca", "a54fa5ff288974c8be900d7f040504f40cabbf3be7305ca99062e9a13796267b", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000SecondColumn", "7715984300f9dfb4d033f84125ed1ffc09cdb310", "ed627dcd0d0a2c846b17b23865a9c4f10636b9695129dfa8e67150fa3a0cf4ce", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineThirdScalar", "44485d7863d8f066b363706dcf39569b578d6478", "8c410a84ed3af5c3e6242347028f799e5cab6dab2ee5d82c93dfe86c1dc06665", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineThirdColumn", "6cfcbdeec2ed15f40a00dfb6956885ee0b303b6c", "468b1ed005c9e7b11d9865266775a218210e4d6e899040a8a33dd021b75db1c7", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineActual196", "9e8c188bfc9506cf921558fdadd6e4a83e97e7c4", "b65003b6a7d8c36dc9ad28eda8fa51b3601b89f46bb5bc98f42824d977c08451", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalElevenNineThirdScalar", "e1d465fea6c200aff712f8459d71cd8beddb75c7", "45c671c13aa4b527b73cf231914e06245fc02146a177d7134ecf2b4f7f758d62", "accepted_artifact"),
    ("P196.Direct196Nongrowth.EarlierOuterPhysical", "b9ec1999d1ad5106754410f4dadf1aea61a7bac0", "08efe271a956d3aeb59f853157121677152788eb221fbd9d74d4128c7c6a9c0b", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalNineThirdGeneral", "c4f4f7d83bf28c7669ae885d467caaaf88e16824", "e82d2314089e81f6a018f08d1131ff7dad9ee7d7ed5c65214f470dd67e19ef91", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalLaterNongrowth", "9b7154c7004fcdc944e412e59c7c32b07e198571", "80cc3a638288dd289030b88b0e011be0d00d7fb1e4eadedfc96368a7add38301", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalNineThirdActual196", "4b3829c2b9e43f0a8bb26db85776fcf9b1486810", "69714b176b963081c31c36ef01ab4c6c6fd8eeaa0c08ef4744bb4a5aa779c3eb", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineActualPredecessors", "87c0307e89b0939d42c5fa24b7e89c05bbf91e2e", "218aad658d0bf7c50fcc2a0f5c699c27b82183dbd82f9ec8440ff75ad83261dc", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineFourthLowerBound", "933bc3a20dcfeae581cf1bbbd52fcadc4b796783", "001e1e1189fce61fa06780a6a211106c418daea08f7857660092860d6453d620", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TenNineActualFourthLowerBound", "fc4e89f93811b5226f86e61fff12520878d01c33", "c9bf6641050303ddb24b3014d8b469460f374f79770b61bb009f5a90a9ef7d4b", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100HeadTenThirdNine", "b4ffefff04455b8a1db1be2e8bd56c6b22abbd55", "26fff7d4344aa6e443816d3ad78de977666b55a098c144c19d9bc43d35ef7c95", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourIncoming", "b5c9e317e9e3ac4c60ed3b306898cd663384b31b", "1a25453eb99ffbb307afaf5f273cd828d3ff575a93570bbdc0079eaa114f7fd8", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourReview", "3100153042a43338ed3e521dbeabbc3cc6e6e4fb", "650f77eb72dc7da29e2d3551f2a75b7ba1a00a540d08914e3cc27ceaec3134bc", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness", "28d3cf0d1f574172c355f4bbf67d365c4380cc75", "9fed33dc5cc9a8aff25561cda908941da6f2179a238219a37969c7d645c6acdb", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100LowActualSeparation", "d5eb821701c18fbe68705bd45be3c37ca6cc1d4a", "b2ed8463029b8d6f18fb432804d71ce27579fa0ef845f0be8e6d183859932739", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000NineFourthScalar", "614fd313d9ee8ef9744692255eb45f780f525844", "c4b9d8b7726c3f7bf0f7d7d4b6509bd1599b99dd095bdd8a99451aabffb5cdc4", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000NineFourthPhysical", "795961937c609be2828326e147ddd5a9f3f5fe96", "2c5472b7df9e0745c3cdac79055fdb1c586cdcfd60d8d39fd59e12f4b566f9a1", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100NineFourth", "a73789666096e29412b5e9493ddc15a23b01e102", "4e5b00b7a1978a277f14ba74dcd5d653e359f1ea1f7af861b9cb90cc9aecff77", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness", "383d2f15ff3fc944f184b607f74494cbd2960a52", "3fda96a98bbed023dcdb505f4cd734b87d310559e864599303a0b617e04040a8", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TwoThirteenElevenSevenColumnObstruction", "9f71145a5dccf1b5f1fbe51b4e3bd0f22107997c", "08565875794fe6929f8d38daade4c808ec2122bf5033ea63f42b91acc4ce6c25", "accepted_artifact"),
    ("P196.Direct196Nongrowth.GrowingHighZeroPredecessorBound", "b16ced14736a4ce7b5ca1bf4799c56bb88194038", "39b645d0a12b1faad3369702e70455dafb34e3b19bb348dfb694aaa7d8d6c851", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourSevenColumnObstruction", "7613fdf10663c735fd9f7c562d49aed3440208af", "f15ab4241354f50adb002686d4e1cf19ca96ee220c48481c71192e5c203af013", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000AncestorFourthScalar", "385c94d1f8f919f1903116f60b62cbb08e5b550d", "a02546ce0d45b3cd557282659e27aa9c4dcdb16b7fd569340f81547ac3bd0500", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical", "4d5bbe672174c03503b875c18067dcbb9d42b8fa", "8ee810a17def2bde1cdb8403cdda2c89d673b5d82c432fccc089054dbc08be36", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourth", "213cbd1374fa1d662455666fbae6c0f187271cfc", "3f027305b1e7edbb2a6561430dfff83eed21f3eaa5fc7c257139ae6bf7150e6b", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar", "55e290350fef55af166dbd847b9ae476cf0de343", "307bd1c4efc1e75b9580afa053722f1ca8d65dedcac55770b5dfe074be4c09ae", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100FourAncestorWitness", "d301dd35b9f0ca5e949773906c411a038d548e58", "e23cdbc12fd34cbfe63ff2c8573cca7248e76b0b08fa49149bf06002394db360", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000OneSixFifteenFourthBound", "b4b2a7eeb0675b6186bf0412866ce74fb6e769b2", "40bcb683de4f3e81e010d7d99ae6c811c3c0258a93a3fcca54149cb99266e9e7", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction", "7108dbaff69b0d3fc85bdc4ae66f112df61a0cf8", "54f71dcaa27db608051cc3217b5369bbf02fa6122e6949c7595178594f74b499", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical", "fb84f6b123cd823ca3519a8d98d437a95a47af43", "8377d566a464262c4bb8bd7527a57b210baf1274708c217e3b3aa3c2ad342a20", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100FourthLow", "0ec33cc32ec20456963d033c62c07ccef0ff5520", "9e04d44749fbb4065f89465b5be03f41a0d0ccad5f72ca9dd323943e618186e9", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenIncomingGrowth", "9d34740a24e3317985c0a284b63a310eeb4a2fc1", "2c7e1dff0bf1775b148d46eddfe4af97aac160602c3675e6aea33f66d864d754", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourNongrowingObstruction", "ee60bfbc80b91e215f2872d5e8640adad9a30bf4", "645393992e767ae0599cdb9b69341ee0ff1a58950fc21c990c370172d6bed29d", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth", "78ba62ecb03a87065c1ee4ccb968bf214f203d11", "3fcdfd20fb9ff854c01de7ca967a0cbd8b5ef35e2e2939fc27c515c07c92e7b3", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100AncestorIncomingGrowth", "951d7aa2d4c92633a43ac48a71b3c30da1c3bb0e", "5958a830981632d65243fdd07be7c13dae39c307ec8881583285b825f05087a3", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalTenNineNineSecondFromLowThirdScalar", "a290f950f1315a8de0fa6142060bbf613f6e3a19", "18b041afd740fd8fb3b300615825dd7db8e63e4b23f1d287b24f0b2c7c260b2c", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalTenNineNineSecondPhysical", "e31a62bf03e67d2410d66a59a4f51478a02d0c77", "dc6817e0c147d9e626d5de33d56634c9ffe1b82064b9951a1bf70cf5d3b951c8", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100SecondFromLowThird", "aeb942401b0b6ed150ac60b5224e68bc2d1f4611", "b044c81473d7470c08e611a904ca6adb0cef3ba174631298a13dd561deaa8edf", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalTenNineNineCorrelatedFourth", "d9e95336f077c7265070540248aeed4a9dbc63e5", "35f85acbeee3e0909294667d524c5a049b7c96294af436a225ac5abec961fb2d", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100CorrelatedFourth", "bdd3c46988bcb1ad68f987ef8298f9bf07314b26", "47fc158c9be1edb38cd1e1f31b4d41381cc20814428e6bad7a22c134bd1e2cc6", "accepted_artifact"),
    ("P196.Direct196Nongrowth.TerminalTenNineNineRefinedFourth", "24f4c7e18f11dbbd0dc521b3c1a6aeeb6bb1f133", "5868bd5c3764d945d19a7a8098e1d28c1546dc89c83ec9deb13949442d58a4c3", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100RefinedFourth", "39c658a6d0cd6ba63c7d32962d17abca7acf0207", "6c274f72589b87aaf0d36d57743982c5fe91d7606f9c3d0f2856940100e7884d", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourGrowingFourthBound", "a02f235d17c3462c4fe1f624be1cef26aa6feb1b", "2b1720639de6919f98856cb4640f24aecd6a43559ef2098e168a0d85e9a7bfa9", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000FiveSevenFourFourthActual", "75c962dd3ee222ebe4a63a090f826847e826d8d2", "84b2e0afb34f6476b1a3e92ccff0e1f7f17a91fb4f24ad1affcebf573c0b2c7e", "accepted_artifact"),
    ("P196.Direct196Nongrowth.GrowingFiveSevenFourFourthTwelveWitness", "0ae6ea980acfe494c6fb2dfa9d682c7e044527ae", "c2fd25e4ca35affb092493ed6201fc29a065b9d17c6d87ef46f5a735ff961129", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100AncestorFourBranches", "4e45ad970feba6cc8f35a46d2a2965e3e160ad4e", "f2cfe15e01d796c2f093df2f1511aa3e16e4a8e2cb960221663ae8a29c3f806f", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink", "caabd64cc0fea1958de3efd7df883398ded36a6d", "04e7ae2e0f5430c75b5a016ac212d426f49232ba3a93ef4bb93864f97f82752e", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100UpstreamFourth", "29b84602a36e9630e1a0989027a7cf3327e0a2c0", "2f61da5f34f18a74e06c7f054ec55296ceee3b0f2759f9049e4d0fce1ce47ee3", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100HighFourthAncestors", "b2b06b1f9931c2c0e4e5143afee2624b4b7daa9e", "312d6432d793ff6df0c7bd12ea29e2d9c987aa0a2e37c54c2ac1ffbb3a40f0bc", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000HighFourthPorts", "a67c94b6a3aa997f97dc7639cb6298a7b7663cbb", "75838909f99e265b059071bae46a001058c27c4c440aa0dcec8eea25241f093b", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100HighFourthPorts", "4423f784656425088398e384b786476a94360b6e", "edc2435ae33d5476bc7e41045b6ba26ac0444d4c65625a4309abafdc85a5ad9b", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction", "a021fa42572d842b55c2d02f85804b9342da65b9", "32ab350bf2ba62e7a273b04efad4435eae206e4a19ba73ea891db8ecc60cfbf6", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000Terminal100HighThirteenExcluded", "0eba3f6030c019414da43bfd0a27bda29db6beb5", "bf217e285bb01c274c9745dad54c02cf3d603161277e479ebac4232daffa9dc0", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000HighFourteenFifthObstruction", "f45051b37b7c7e543e673e9dbc6d5bb61171fab8", "1f8df6dbb6821f4190a29f59849868c12ca0e7d562ea726edcb9685bfe5be16e", "accepted_artifact"),
    ("P196.Direct196Nongrowth.Earlier000HighFourteenFifthPhysical", "7ddac588cfdd1a864af82507ca087540638cc481", "8392ba1024a4a550aa7dc5055e7f3b509dbf5b2df99b6ce1026a63ef3926b282", "accepted_artifact"),
]

def now():
    value = time.time()
    return {"unix": value, "utc": datetime.datetime.fromtimestamp(
        value, datetime.timezone.utc).isoformat()}

def identity(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }

def file_identity(path):
    count = path.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(count).encode() + b"\0")
    observed = 0
    with path.open("rb") as stream:
        while True:
            chunk = stream.read(1024 * 1024)
            if not chunk:
                break
            observed += len(chunk)
            sha.update(chunk)
            git.update(chunk)
    if observed != count:
        raise RuntimeError("File size changed during authentication: " + str(path))
    return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def require_identity(actual, pin, label):
    if actual["bytes"] != pin["bytes"] or actual["sha256"] != pin["sha256"]:
        raise RuntimeError("Byte identity mismatch: " + label)
    expected_git = pin.get("git_blob") or pin.get("computed_git_blob")
    if expected_git and actual["git_blob"] != expected_git:
        raise RuntimeError("Git blob mismatch: " + label)

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n",
                    encoding="utf-8")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", type=pathlib.Path, required=True)
    parser.add_argument("--observations", type=pathlib.Path, required=True)
    parser.add_argument("--prior-log", type=pathlib.Path, required=True)
    parser.add_argument("--donor", type=pathlib.Path, required=True)
    parser.add_argument("--blob-cache", type=pathlib.Path, required=True)
    parser.add_argument("--cache-index", type=pathlib.Path, required=True)
    parser.add_argument("--evidence", type=pathlib.Path, required=True)
    parser.add_argument("--activation-record", type=pathlib.Path, required=True)
    parser.add_argument("--lean-root", type=pathlib.Path, required=True)
    parser.add_argument("--checker-executable", type=pathlib.Path, required=True)
    parser.add_argument("--runtime-authentication", type=pathlib.Path, required=True)
    parser.add_argument("--materialization-receipt", type=pathlib.Path, required=True)
    parser.add_argument("--compact-archive", type=pathlib.Path, required=True)
    parser.add_argument("--execute", action="store_true")
    args = parser.parse_args()
    if not args.execute:
        raise SystemExit("Unexecuted template; explicit --execute requires Root scope adoption.")
    raw_manifest = args.manifest.read_bytes()
    M = json.loads(raw_manifest)
    if M["status"] != "NOT_EXECUTED_NOT_DEPLOYED":
        raise RuntimeError("Unexpected template status")
    if M["repository"] != EXPECTED_REPOSITORY:
        raise RuntimeError("Wrong repository")
    if [(x["module"], x["source"]["git_blob"], x["audit"]["git_blob"])
            for x in M["targets"]] != EXPECTED_TARGETS:
        raise RuntimeError("Target list is not the exact authorized audit-only plus nine-module sequence")
    if [(x["module"], x["object"]["git_blob"]) for x in M["providers"]
            if x["artifact_only_pending_git_copy"]] != EXPECTED_PENDING_GIT_COPIES:
        raise RuntimeError("Unexpected artifact-only pending Git copy scope")
    if [(p["module"], p["source"]["git_blob"], p["object"]["sha256"], p["origin"])
            for p in M["providers"]] != EXPECTED_PROVIDERS:
        raise RuntimeError("Accepted provider set differs from the frozen sixty-four objects")
    artifact_providers = [p for p in M["providers"] if p["origin"] == "accepted_artifact"]
    if len(artifact_providers) != 64:
        raise RuntimeError("Expected exactly sixty-four accepted artifact objects")
    if M["prior_run"]["run_id"] != 52501904599 or M["prior_run"]["artifact"]["id"] != 18135378743:
        raise RuntimeError("Wrong accepted artifact generation")
    if platform.system() != M["platform"]["system"] or platform.machine() != M["platform"]["machine"]:
        raise RuntimeError("Donor-compatible Linux x86_64 is required")
    raw_activation = args.activation_record.read_bytes()
    activation = json.loads(raw_activation)
    if (activation.get("schema") != "p196.local-native-activation.v1" or
            activation.get("authorized") is not True or
            activation.get("repository") != EXPECTED_REPOSITORY or
            activation.get("branch") != M["branch"] or
            activation.get("execution_kind") != "LOCAL"):
        raise RuntimeError("A matching explicit Root local activation is required")
    require_identity(file_identity(pathlib.Path(__file__).resolve()), activation["runner"],
                     "Root activated runner")
    require_identity(identity(raw_manifest), activation["manifest"], "Root activated manifest")
    if activation["target_modules"] != [x["module"] for x in M["targets"]]:
        raise RuntimeError("Root activation target sequence differs")
    if activation["prior_result_git_blob"] != M["prior_run"]["exact_result_file"]["git_blob"]:
        raise RuntimeError("Root activation prior result differs")
    if (not isinstance(activation["claim_fence"], int) or activation["claim_fence"] <= 0 or
            not activation["claim_owner"] or not activation["claim"] or
            not re.fullmatch(r"[0-9a-f]{40}", activation["source_commit"])):
        raise RuntimeError("Root activation lacks its current coordination identity")
    actual_ref = "refs/heads/" + M["branch"]
    expected_modes = ["AUDIT_ONLY_REUSE_PRIOR_COMPILE_REPLAY"] + ["COMPILE_REPLAY_AUDIT"] * 9
    if [x["native_mode"] for x in M["targets"]] != expected_modes:
        raise RuntimeError("Wrong completed-stage reuse plan")
    gate_sequence = [t["module"].split(".")[-1] + "-" + suffix
                     for i, t in enumerate(M["targets"])
                     for suffix in (("imported-audit",) if i == 0 else
                                    ("compile", "official-replay", "imported-audit"))]
    if gate_sequence != M["remaining_native_stage_sequence"] or len(gate_sequence) != 28:
        raise RuntimeError("Wrong exact remaining native gate sequence")
    lean_root = args.lean_root.resolve(strict=True)
    if str(lean_root) != M["local_execution"]["lean_root"]:
        raise RuntimeError("Unexpected shared Lean root")
    lean_executable = lean_root / "bin" / "lean"
    executable = args.checker_executable.resolve(strict=True)
    if str(executable) != M["local_execution"]["checker_executable"]:
        raise RuntimeError("Unexpected shared official checker path")

    donor = args.donor.resolve(strict=True)
    out = args.evidence.resolve()
    out.mkdir(parents=True, exist_ok=False)
    work = pathlib.Path(tempfile.mkdtemp(
        prefix="p196-local-g14-audit-nine-", dir=str(out)))
    src = work / "src"
    lib = out / "objects" / "lib" / "lean"
    audits = out / "audits"
    for path in (src, lib, audits, out / "logs", out / "api",
                 out / "sources", out / "runtime", out / "prior-run",
                 out / "accepted-sources", out / "accepted-carriers",
                 out / "historical-receipts", out / "frozen-blob-cache",
                 out / "prior-setup-failure", out / "artifact-only-pending-git"):
        path.mkdir(parents=True, exist_ok=True)
    (src / "lean-toolchain").write_text(M["toolchain"] + "\n")
    (out / "template-manifest.json").write_bytes(raw_manifest)
    (out / "ROOT_ACTIVATION.json").write_bytes(raw_activation)
    env = {key: value for key, value in os.environ.items()
           if "TOKEN" not in key and key not in ("LEAN_PATH", "LEAN_SYSROOT")}
    env.update(ELAN_TOOLCHAIN=M["toolchain"], LEAN_NUM_THREADS="1",
               PYTHONDONTWRITEBYTECODE="1")
    result = {
        "schema": "p196.local-g14-audit-nine-native-result.v1",
        "status": "STARTED_NOT_VERIFIED",
        "claim": activation["claim"],
        "claim_fence": activation["claim_fence"],
        "claim_owner": activation["claim_owner"],
        "started_at": now(),
        "source_commit": activation["source_commit"],
        "source_ref": actual_ref,
        "execution_kind": "LOCAL",
        "execution_id": activation["execution_id"],
        "activation_record": identity(raw_activation),
        "historical_workflow_run_id": M["prior_run"]["run_id"],
        "template_manifest": identity(raw_manifest),
        "prior_run": M["prior_run"],
        "prior_failure": M["prior_failure"],
        "explicit_selected_repair": M["targets"][0]["repair_record"],
        "new_modules": [x["module"] for x in M["targets"]],
        "accepted_provider_rebuilds": 0,
        "accepted_provider_replays": 0,
        "checker_rebuilds": 0,
        "branch_mutations": 0,
        "commit_creations": 0,
        "ref_mutations": 0,
        "native_retries": 0,
        "native_stages": [],
        "modules": [],
        "durable_objects": [],
        "artifact_only_pending_git_objects": [],
        "new_git_blob_api_reads": 0,
        "new_git_blob_api_writes": 0,
        "new_raw_publication_copies": 0,
    }
    receipts = []
    protected = []
    cached_blob_entries = {}
    cached_blob_bytes = {}
    write_json(out / "RESULT.json", result)

    def persist():
        write_json(out / "RESULT.json", result)
        write_json(out / "STAGES.json", receipts)

    def get_blob(pin, label):
        """Return exact authenticated UTF8 cache bytes; never use a network route."""
        key = pin["git_blob"]
        if key not in cached_blob_entries or label not in cached_blob_entries[key]["labels"]:
            raise RuntimeError("Unlisted checked-in blob input: " + label)
        data = cached_blob_bytes[key]
        require_identity(identity(data), pin, "checked-in cache " + label)
        return data


    def artifact_file(relative):
        path = donor / relative
        resolved = path.resolve(strict=True)
        if not resolved.is_relative_to(donor) or path.is_symlink() or not path.is_file():
            raise RuntimeError("Invalid artifact file: " + relative)
        return path

    def unchanged():
        for path, pin in protected:
            require_identity(file_identity(path), pin, str(path))

    def command(stage, argv, target=False, override=None):
        if target:
            index = len(result["native_stages"])
            if (index >= len(M["remaining_native_stage_sequence"]) or
                    stage != M["remaining_native_stage_sequence"][index]):
                raise RuntimeError("Unlisted, repeated or out-of-order native stage: " + stage)
        stage_env = env.copy()
        if override:
            stage_env.update(override)
        wall = M["limits"]["target_wall_seconds"] if target else M["limits"]["setup_wall_seconds"]
        record = {"stage": stage, "command": list(map(str, argv)), "cwd": str(src),
                  "started_at": now(), "wall_limit_seconds": wall,
                  "target_stage": target, "automatic_retries": 0}
        write_json(out / "logs" / (stage + ".started.json"), record)
        log_path = out / "logs" / (stage + ".log")
        started = time.monotonic()
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        process = None
        timed_out = False
        def limits():
            cpu = M["limits"]["target_cpu_seconds"]
            resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu))
            space = M["limits"]["target_address_space_bytes"]
            resource.setrlimit(resource.RLIMIT_AS, (space, space))
        try:
            # Direct file capture preserves partial output during an interruption.
            with log_path.open("wb") as stream:
                process = subprocess.Popen(
                    list(map(str, argv)), cwd=src, env=stage_env,
                    stdout=stream, stderr=subprocess.STDOUT, start_new_session=True,
                    preexec_fn=limits if target else None)
                try:
                    process.wait(timeout=wall)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=3)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
            if process.returncode != 0 or timed_out:
                raise RuntimeError("First stage failure: " + stage)
            return log_path.read_bytes()
        except BaseException as error:
            if process is not None and process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
            record["failure"] = type(error).__name__ + ": " + str(error)
            raise
        finally:
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            record.update(returncode=None if process is None else process.returncode,
                          timeout=timed_out, finished_at=now(),
                          elapsed_seconds=time.monotonic() - started,
                          child_user_seconds=after.ru_utime - before.ru_utime,
                          child_system_seconds=after.ru_stime - before.ru_stime,
                          cumulative_child_maxrss_kib=after.ru_maxrss,
                          log=file_identity(log_path) if log_path.exists() else None)
            receipts.append(record)
            write_json(out / "logs" / (stage + ".json"), record)
            if target:
                result["native_stages"].append(record)
            persist()
            print("P196_STAGE_RECEIPT " + json.dumps(record, sort_keys=True), flush=True)
            if log_path.exists() and (target or record.get("failure")):
                print(log_path.read_text(encoding="utf-8", errors="replace"), flush=True)

    def axiom_observations(output, expected, stage):
        text = output.decode("utf-8", errors="replace")
        observed = {}
        entries = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text)
        for name, values in entries:
            if name in observed:
                raise RuntimeError("Duplicate axiom observation in " + stage)
            observed[name] = [x.strip() for x in values.split(",") if x.strip()]
        for name in re.findall(r"'([^']+)'\s+does not depend on any axioms", text):
            if name in observed:
                raise RuntimeError("Duplicate axiom observation in " + stage)
            observed[name] = []
        write_json(out / "logs" / (stage + ".axioms.json"),
                   {"expected": expected, "observed": observed})
        if set(observed) != set(expected) or len(expected) != len(set(expected)):
            raise RuntimeError("Missing or unexpected axiom endpoint in " + stage)
        for values in observed.values():
            if not set(values).issubset(set(M["allowed_axioms"])):
                raise RuntimeError("Unapproved axiom dependency in " + stage)
        if "sorryAx" in text or re.search(r"(^|\n).*error:", text):
            raise RuntimeError("Admitted dependency or error in " + stage)
        return observed

    try:
        raw_cache_index = args.cache_index.read_bytes()
        require_identity(identity(raw_cache_index), M["input_cache"]["index"],
                         "checked-in UTF8 cache index")
        cache_index = json.loads(raw_cache_index.decode("utf-8"))
        required_inputs = [(M["prior_failure"]["repair_record"], "explicit-selected-repair")]
        required_inputs.extend((item["pin"], item["label"])
                               for item in M["setup_failure_403"]["files"])
        for target in M["targets"]:
            leaf = target["module"].split(".")[-1]
            required_inputs.extend(((target["source"], leaf + "-source"),
                                    (target["audit"], leaf + "-audit")))
        expected_cache = {}
        for pin, label in required_inputs:
            key = pin["git_blob"]
            row = expected_cache.setdefault(key, {
                "bytes": pin["bytes"], "git_blob": key, "sha256": pin["sha256"],
                "filename": key + ".utf8", "labels": []})
            require_identity(row, pin, "cache index required input " + label)
            row["labels"].append(label)
        expected_index = {
            "schema": "p196.pinned-utf8-blob-cache.v1",
            "entries": sorted(expected_cache.values(), key=lambda row: row["git_blob"]),
        }
        if cache_index != expected_index or len(expected_cache) != M["input_cache"]["entry_count"]:
            raise RuntimeError("Cache index is not the exact complete pinned input set")
        if args.blob_cache.is_symlink():
            raise RuntimeError("Checked-in cache directory must not be a symlink")
        blob_cache = args.blob_cache.resolve(strict=True)
        if not blob_cache.is_dir():
            raise RuntimeError("Checked-in cache directory is absent")
        expected_names = {row["filename"] for row in cache_index["entries"]}
        if {path.name for path in blob_cache.iterdir()} != expected_names:
            raise RuntimeError("Checked-in cache files differ from the exact index")
        for row in cache_index["entries"]:
            if not re.fullmatch(r"[0-9a-f]{40}\.utf8", row["filename"]):
                raise RuntimeError("Unexpected checked-in cache filename")
            path = blob_cache / row["filename"]
            if path.is_symlink() or not path.is_file() or path.resolve(strict=True).parent != blob_cache:
                raise RuntimeError("Invalid checked-in cache file")
            data = path.read_bytes()
            require_identity(identity(data), row, "checked-in cache " + row["filename"])
            data.decode("utf-8")
            copy = out / "frozen-blob-cache" / row["filename"]
            copy.write_bytes(data)
            require_identity(file_identity(copy), row, "evidence cache copy")
            cached_blob_entries[row["git_blob"]] = row
            cached_blob_bytes[row["git_blob"]] = data
            protected.extend(((path, row), (copy, row)))
        (out / "INPUT_BLOB_CACHE_INDEX.json").write_bytes(raw_cache_index)
        protected.append((args.cache_index.resolve(strict=True), M["input_cache"]["index"]))
        result["input_cache"] = {
            "status": "EXACT_CHECKED_IN_UTF8_INPUTS",
            "index": identity(raw_cache_index),
            "authenticated_files": len(cached_blob_entries),
            "git_blob_api_reads": 0,
        }
        setup_inputs = {}
        for item in M["setup_failure_403"]["files"]:
            if pathlib.Path(item["name"]).name != item["name"]:
                raise RuntimeError("Invalid archived setup evidence filename")
            data = get_blob(item["pin"], item["label"])
            path = out / "prior-setup-failure" / item["name"]
            path.write_bytes(data)
            require_identity(file_identity(path), item["pin"], "archived setup403 evidence")
            setup_inputs[item["name"]] = data
        setup_observations = json.loads(setup_inputs["Observations.json"])
        setup_result = setup_observations["original_result"]
        if (setup_observations["run"] != M["setup_failure_403"]["run_id"] or
                setup_observations["job"] != M["setup_failure_403"]["job_id"] or
                setup_observations["commit"] != M["setup_failure_403"]["source_commit"] or
                setup_observations["status"] != "SETUP_FAILED_BEFORE_ANY_NATIVE_GATE"):
            raise RuntimeError("Archived setup403 provenance differs")
        if (setup_result["native_stages"] or setup_result["modules"] or
                setup_result["failure"]["type"] != "HTTPError" or
                setup_result["failure"]["message"] != "HTTP Error 403: Forbidden"):
            raise RuntimeError("Archived setup403 was not the observed zero-native failure")
        if json.loads(setup_inputs["OriginalStdout.json"]) != setup_result:
            raise RuntimeError("Archived setup403 stdout differs from its exact observation")
        if setup_observations["artifact"]["id"] == M["prior_run"]["artifact"]["id"]:
            raise RuntimeError("Partial setup evidence must not be used as the accepted donor")
        result["archived_setup_failure_403"] = {
            "run_id": setup_observations["run"], "job_id": setup_observations["job"],
            "source_commit": setup_observations["commit"],
            "native_stage_count": 0, "accepted_new_module_count": 0,
            "partial_artifact_is_provider_donor": False,
            "files": M["setup_failure_403"]["files"],
        }
        persist()
        raw_observations = args.observations.read_bytes()
        raw_prior_log = args.prior_log.read_bytes()
        require_identity(identity(raw_observations), M["prior_run"]["observations"], "frozen observations")
        require_identity(identity(raw_prior_log), M["prior_run"]["whole_job_log"], "whole original job log")
        observations = json.loads(raw_observations)
        (out / "prior-run" / "FrozenObservations.json").write_bytes(raw_observations)
        (out / "prior-run" / "OriginalJob.log").write_bytes(raw_prior_log)
        raw_materialization = args.materialization_receipt.read_bytes()
        require_identity(identity(raw_materialization), M["local_execution"]["materialization_receipt"],
                         "Root original-archive materialization receipt")
        materialization = json.loads(raw_materialization)
        expected_artifact = M["prior_run"]["artifact"]
        if (materialization["original_artifact"] != expected_artifact["id"] or
                materialization["original_zip_bytes"] != expected_artifact["size_in_bytes"] or
                materialization["original_zip_sha256"] != expected_artifact["digest"].removeprefix("sha256:") or
                materialization["all_member_bytes_verified"] is not True or
                materialization["proof_operations"] != 0):
            raise RuntimeError("Original archive materialization provenance differs")
        require_identity(file_identity(args.compact_archive),
                         M["local_execution"]["compact_archive"], "lossless local archive")
        if (materialization["local_compact_bytes"] != M["local_execution"]["compact_archive"]["bytes"] or
                materialization["local_compact_sha256"] != M["local_execution"]["compact_archive"]["sha256"]):
            raise RuntimeError("Lossless archive receipt differs")
        if observations["artifact"] != expected_artifact:
            raise RuntimeError("Frozen original artifact metadata differs")
        (out / "LOCAL_MATERIALIZATION.json").write_bytes(raw_materialization)
        write_json(out / "PRIOR_ARTIFACT_OBSERVED.json",
                   {"observed_at": now(), "metadata": expected_artifact,
                    "transport": "EXISTING_AUTHENTICATED_LOSSLESS_LOCAL_ARCHIVE",
                    "new_network_calls": 0})
        raw_runtime_authentication = args.runtime_authentication.read_bytes()
        require_identity(identity(raw_runtime_authentication),
                         M["local_execution"]["runtime_authentication"], "Root shared runtime receipt")
        runtime_authentication = json.loads(raw_runtime_authentication)
        if (runtime_authentication["version"] != M["lean_version_exact"] or
                runtime_authentication["proof_operations"] != 0):
            raise RuntimeError("Shared runtime authentication provenance differs")
        for path, pin in ((lean_executable, M["runtime_pins"]["lean_executable"]),
                          (executable, M["checker"]["executable"])):
            require_identity(file_identity(path), pin, "exact shared runtime binary")
            receipt = next(x for x in runtime_authentication["files"] if x["path"] == str(path))
            require_identity(receipt, pin, "Root authenticated runtime binary")
            protected.append((path, pin))
        (out / "SHARED_RUNTIME_AUTHENTICATION.json").write_bytes(raw_runtime_authentication)
        for relative in M["original_evidence_files"]:
            data = artifact_file(relative).read_bytes()
            (out / "prior-run" / relative).write_bytes(data)
        prior_result_bytes = artifact_file("RESULT.json").read_bytes()
        require_identity(identity(prior_result_bytes), M["prior_run"]["exact_result_file"],
                         "exact original RESULT.json")
        prior_result = json.loads(prior_result_bytes)
        if prior_result != observations["original_final_result"]:
            raise RuntimeError("Original RESULT differs from the frozen log observation")
        if prior_result["status"] != M["prior_run"]["required_status"]:
            raise RuntimeError("Expected the preserved partial-success/first-failure result")
        if prior_result["source_commit"] != M["prior_run"]["source_commit"]:
            raise RuntimeError("Prior result source commit differs")
        prior_native = prior_result["native_stages"]
        count = M["prior_run"]["successful_prefix_native_stages"]
        partial_count = M["prior_run"]["unaccepted_partial_success_native_stages"]
        if (len(prior_native) != M["prior_run"]["native_stage_count"] or
                count != 12 or partial_count != 2 or len(prior_native) != count + partial_count + 1):
            raise RuntimeError("Prior stage sequence differs")
        expected_prefix = [
            module.split(".")[-1] + "-" + suffix
            for module in M["prior_run"]["accepted_prefix_modules"]
            for suffix in ("compile", "official-replay", "imported-audit")]
        if [r["stage"] for r in prior_native[:count]] != expected_prefix:
            raise RuntimeError("Prior accepted prefix stage order differs")
        for row in prior_native[:count]:
            if row["returncode"] != 0 or row.get("failure") or row.get("timeout"):
                raise RuntimeError("Prior accepted prefix has an unsuccessful native gate")
        partial = M["prior_run"]["unaccepted_partial_target"]
        if (partial["module"] != M["prior_failure"]["module"] or
                partial["module"] != M["targets"][0]["module"] or
                partial["status"] != "COMPILE_PASS_REPLAY_PASS_AUDIT_FAILED_NOT_ACCEPTED"):
            raise RuntimeError("Prior unaccepted partial target differs")
        partial_rows = prior_native[count:count + partial_count]
        expected_partial = [partial["module"].split(".")[-1] + "-" + suffix
                            for suffix in ("compile", "official-replay")]
        if [row["stage"] for row in partial_rows] != expected_partial:
            raise RuntimeError("Prior unaccepted compile/replay order differs")
        for row in partial_rows:
            if row["returncode"] != 0 or row.get("failure") or row.get("timeout"):
                raise RuntimeError("Prior unaccepted compile/replay was not successful")
        if partial["stages"] != prior_native[count:]:
            raise RuntimeError("Preserved unaccepted partial receipts differ")
        failed = prior_native[count + partial_count]
        if failed["stage"] != M["prior_failure"]["stage"] or failed["returncode"] != 1:
            raise RuntimeError("Original first failure differs")
        require_identity(failed["log"], M["prior_failure"]["log"], "original failure log receipt")
        if [r["module"] for r in prior_result["modules"]] != M["prior_run"]["accepted_prefix_modules"]:
            raise RuntimeError("Prior accepted modules are not exactly the four-module prefix")
        require_identity(prior_result["durable_manifest"],
                         M["prior_run"]["previous_durable_manifest"], "already exported seven-object custody")
        prior_checker_manifest = json.loads(artifact_file("CHECKER.json").read_bytes())
        if prior_checker_manifest["prior_custody_unchanged"] != prior_result["checker"]:
            raise RuntimeError("Original checker custody differs from its accepted result")
        require_identity(prior_checker_manifest["copied_executable"],
                         M["checker"]["executable"], "prior copied checker receipt")
        if prior_checker_manifest["recompiled"] or prior_checker_manifest["copied_mode"] != "0o755":
            raise RuntimeError("Prior checker copy mode/custody differs")
        prior_stages = json.loads(artifact_file("STAGES.json").read_bytes())
        if prior_stages != observations["original_stage_receipts"]:
            raise RuntimeError("Original stage receipts differ from the full job log")
        if len(prior_stages) != M["prior_run"]["total_stage_count"]:
            raise RuntimeError("Prior stage count differs")
        require_identity(file_identity(artifact_file("SHA256SUMS.json")),
                         M["local_execution"]["original_checksums"], "exact original checksum manifest")
        original_sums = json.loads(artifact_file("SHA256SUMS.json").read_bytes())
        for relative in M["original_evidence_files"]:
            if relative != "SHA256SUMS.json":
                require_identity(file_identity(artifact_file(relative)),
                                 original_sums[relative], "original evidence " + relative)
        original_providers = json.loads(artifact_file("RESTORED_PROVIDERS.json").read_bytes())
        if original_providers != prior_result["accepted_providers"]:
            raise RuntimeError("Original restored-provider receipts differ from the exact final result")
        inherited = [p for p in artifact_providers if p["artifact_acceptance_kind"] == "inherited"]
        if {x["module"] for x in original_providers} != {x["module"] for x in inherited}:
            raise RuntimeError("Prior inherited sixty-provider set differs")
        prior_new = [p for p in artifact_providers if p["artifact_acceptance_kind"] == "prior_new_module"]
        if {x["module"] for x in prior_result["modules"]} != {x["module"] for x in prior_new}:
            raise RuntimeError("Prior accepted four-module set differs")
        for root_name in ("logs", "sources", "audits", "historical-receipts", "accepted-carriers", "prior-run",
                          "frozen-blob-cache", "prior-setup-failure"):
            for path in sorted((donor / root_name).rglob("*")):
                if path.is_file():
                    relative = str(path.relative_to(donor))
                    checked = artifact_file(relative)
                    if relative not in original_sums:
                        raise RuntimeError("Original evidence lacks a checksum receipt")
                    require_identity(file_identity(checked), original_sums[relative], relative)
                    dest = out / "prior-run" / relative
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(checked, dest)
        for kind in ("original_source", "original_audit", "log"):
            pin = M["prior_failure"][kind]
            require_identity(file_identity(artifact_file(pin["artifact_path"])), pin,
                             "preserved failed target " + kind)
        require_identity(file_identity(artifact_file("DURABLE_OBJECTS.json")),
                         M["prior_run"]["previous_durable_manifest"],
                         "previous seven-object durable manifest")
        repair_bytes = get_blob(M["prior_failure"]["repair_record"], "explicit-selected-repair")
        (out / "SELECTED_REPAIR.json").write_bytes(repair_bytes)
        repair = json.loads(repair_bytes)
        if repair["measured_failure"]["stage_receipts"] != partial["stages"]:
            raise RuntimeError("Namespace repair binds different prior stage receipts")
        for item in repair["repairs"]:
            target = next(x for x in M["targets"] if x["module"] == item["module"])
            for kind, pin in (("source", item["source"]), ("audit", item["selected_audit"])):
                require_identity(target[kind], pin, "namespace repair " + target["module"] + " " + kind)
            original_path = "audits/" + target["module"].split(".")[-1] + "Audit.lean"
            old_audit = artifact_file(original_path).read_bytes()
            require_identity(identity(old_audit), item["original_audit"], "literal original audit")
            selected_audit = get_blob(target["audit"], target["module"].split(".")[-1] + "-audit")
            anchor = repair["insertion"]["anchor"].encode("utf-8")
            insertion = repair["insertion"]["text"].encode("utf-8")
            if old_audit.count(anchor) != 1 or selected_audit != old_audit.replace(anchor, anchor + insertion, 1):
                raise RuntimeError("Audit change exceeds the two reviewed namespace opens")
        if len(repair["repairs"]) != 3:
            raise RuntimeError("Namespace repair target scope differs")
        require_identity(M["targets"][0]["source"], M["prior_failure"]["original_source"],
                         "unchanged G14 source")
        if M["targets"][0]["audit"] != M["prior_failure"]["selected_audit"]:
            raise RuntimeError("Selected repaired G14 audit differs")
        expected_paths = {x["object"]["artifact_path"] for x in artifact_providers}
        observed_paths = {str(p.relative_to(donor)) for p in
                          (donor / "objects" / "lib" / "lean" / "P196").rglob("*.olean")}
        failed_object = M["prior_failure"]["optional_unaccepted_object_path"]
        if failed_object in expected_paths:
            raise RuntimeError("Partial G14 must not be an already accepted provider")
        if observed_paths != expected_paths | {failed_object}:
            raise RuntimeError("Artifact objects differ from64 accepted objects and the exact partial G14")
        original_partial_object = artifact_file(failed_object)
        compiled_partial_pin = M["prior_failure"]["partial_object"]
        require_identity(file_identity(original_partial_object), compiled_partial_pin,
                         "original compiled/replayed G14 object")
        require_identity(file_identity(original_partial_object), original_sums[failed_object],
                         "original partial object checksum")
        partial_module_path = pathlib.Path(*partial["module"].split("."))
        resumed_object = lib / partial_module_path.with_suffix(".olean")
        resumed_object.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original_partial_object, resumed_object)
        require_identity(file_identity(resumed_object), compiled_partial_pin,
                         "same object copied solely for its repaired imported audit")
        resumed_object.chmod(0o444)
        protected.append((resumed_object, compiled_partial_pin))
        partial_receipt = {
            "module": partial["module"], "object": compiled_partial_pin,
            "prior_result": M["prior_run"]["exact_result_file"],
            "original_compile": partial_rows[0], "original_official_replay": partial_rows[1],
            "original_failed_audit": failed, "accepted_before_this_continuation": False,
            "resumption_mode": "AUDIT_ONLY_SAME_OBJECT",
            "compile_repeated": False, "official_replay_repeated": False}
        write_json(out / "RESUMED_PARTIAL_OBJECT.json", partial_receipt)
        result["resumed_partial_object"] = partial_receipt
        result["completed_partial_stage_repeats"] = 0
        restored_rows = []
        for provider in artifact_providers:
            row = {"module": provider["module"], "restored_at": now(),
                   "recompiled": False, "replayed": False}
            actual_members = {}
            for kind in ("source", "object", "trace", "audit"):
                if kind not in provider:
                    continue
                pin = provider[kind]
                path = artifact_file(pin["artifact_path"])
                actual = file_identity(path)
                require_identity(actual, pin, provider["module"] + " " + kind)
                require_identity(actual, original_sums[pin["artifact_path"]],
                                 "Original checksum: " + pin["artifact_path"])
                actual_members[kind] = actual
                if kind == "object":
                    dest = lib / pathlib.Path(*provider["module"].split(".")).with_suffix(".olean")
                else:
                    suffix = {"source": ".lean", "trace": ".trace", "audit": ".audit.lean"}[kind]
                    dest = out / "accepted-sources" / (provider["module"] + suffix)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, dest)
                require_identity(file_identity(dest), pin, "restored " + kind)
                if kind == "object":
                    dest.chmod(0o444)
                    protected.append((dest, pin))
                    row["object_path"] = str(dest)
                row[kind] = actual
            observed_imports = re.findall(
                r"^import ([^\n]+)$",
                artifact_file(provider["source"]["artifact_path"]).read_text(encoding="utf-8"),
                re.MULTILINE)
            if observed_imports != provider["imports"]:
                raise RuntimeError("Accepted source import list differs")
            old_rows = original_providers if provider["artifact_acceptance_kind"] == "inherited" else prior_result["modules"]
            old = next(x for x in old_rows if x["module"] == provider["module"])
            for kind, actual in actual_members.items():
                require_identity(actual, old[kind], "accepted receipt " + provider["module"] + " " + kind)
            if provider["artifact_acceptance_kind"] == "prior_new_module":
                if any(old[k] != "PASS" for k in ("compile", "official_replay", "imported_full_audit")):
                    raise RuntimeError("Prior module lacks three successful acceptance gates")
            if "object_trace_key" in provider:
                key = hashlib.sha256(M["toolchain"].encode())
                for kind in ("object", "trace"):
                    with artifact_file(provider[kind]["artifact_path"]).open("rb") as stream:
                        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                            key.update(chunk)
                if key.hexdigest() != provider["object_trace_key"]:
                    raise RuntimeError("Accepted provider toolchain/object/trace key differs")
            restored_rows.append(row)
        write_json(out / "RESTORED_PROVIDERS.json", restored_rows)
        checker_pin = M["checker"]["executable"]
        require_identity(file_identity(executable), checker_pin, "accepted shared checker")
        require_identity(file_identity(executable),
                         original_sums[M["checker"]["artifact_path"]], "original checker checksum")
        if executable.stat().st_mode & 0o111 == 0:
            raise RuntimeError("Shared checker is not executable")
        checker_source = artifact_file(M["checker"]["source_artifact_path"])
        require_identity(file_identity(checker_source), M["checker"]["source_main"],
                         "accepted official checker Main.lean")
        shutil.copyfile(checker_source, out / "runtime" / "Main.lean")
        write_json(out / "CHECKER.json", {
            "prior_custody_unchanged": prior_result["checker"],
            "authenticated_at": now(), "borrowed_executable": file_identity(executable),
            "borrowed_path": str(executable), "copied": False, "recompiled": False})
        result["checker"] = prior_result["checker"]
        unchanged()

        # Retain the donor's actual seven-object Git custody without republishing.
        for name in ("DURABLE_OBJECTS.json", "DURABLE_MANIFEST_RECEIPT.json"):
            data = artifact_file(name).read_bytes()
            require_identity(identity(data), original_sums[name], "inherited Git custody " + name)
            path = out / name
            path.write_bytes(data)
            require_identity(file_identity(path), original_sums[name], "copied inherited Git custody")
            protected.append((path, original_sums[name]))
        result["durable_objects"] = prior_result["durable_objects"]
        result["durable_manifest"] = prior_result["durable_manifest"]
        result["inherited_git_custody_unchanged"] = True

        # Preserve the previous eight artifact-only copies and receipts unchanged.
        pending_manifest_path = M["accepted_object_custody"]["manifest_path"]
        pending_receipt_path = M["accepted_object_custody"]["receipt_path"]
        for name in (pending_manifest_path, pending_receipt_path):
            data = artifact_file(name).read_bytes()
            require_identity(identity(data), original_sums[name],
                             "inherited artifact-only metadata " + name)
            path = out / name
            path.write_bytes(data)
            require_identity(file_identity(path), original_sums[name],
                             "copied artifact-only metadata " + name)
            protected.append((path, original_sums[name]))
        pending_bytes = artifact_file(pending_manifest_path).read_bytes()
        require_identity(identity(pending_bytes),
                         M["prior_run"]["previous_artifact_only_manifest"],
                         "inherited artifact-only manifest")
        pending = json.loads(pending_bytes)
        pending_receipt = json.loads(artifact_file(pending_receipt_path).read_bytes())
        if pending_receipt != prior_result["artifact_only_pending_git_manifest"]:
            raise RuntimeError("Prior artifact-only manifest receipt differs")
        if (pending["status"] != "ARTIFACT_ONLY_PENDING_GIT" or
                pending["published_to_git"] is not False or
                pending["copying_recompiled"] or pending["copying_replayed"]):
            raise RuntimeError("Prior artifact-only custody qualification differs")
        if (pending["objects"] != prior_result["artifact_only_pending_git_objects"] or
                pending["objects"] != M["prior_run"]["previous_artifact_only_objects"]):
            raise RuntimeError("Prior eight artifact-only object receipts differ")
        if ([row["module"] for row in pending["objects"]] != M["accepted_object_custody"]["objects"] or
                len(pending["objects"]) != 8 or M["accepted_object_custody"]["new_copy_objects"]):
            raise RuntimeError("Unexpected inherited artifact-only custody scope")
        for row in pending["objects"]:
            receipt = row["object"]
            expected_path = "artifact-only-pending-git/" + row["module"].split(".")[-1] + ".olean"
            if (receipt["artifact_path"] != expected_path or
                    receipt["custody_status"] != "ARTIFACT_ONLY_PENDING_GIT" or
                    receipt["published_to_git"] is not False or
                    "git_blob" in receipt or "computed_git_blob" not in receipt):
                raise RuntimeError("Inherited artifact-only object receipt is misqualified")
            original = artifact_file(expected_path)
            require_identity(file_identity(original), receipt, "original artifact-only raw copy")
            require_identity(file_identity(original), original_sums[expected_path],
                             "original artifact-only checksum")
            dest = out / expected_path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, dest)
            require_identity(file_identity(dest), receipt, "independent restored artifact-only reread")
            dest.chmod(0o444)
            protected.append((dest, receipt))
        result["artifact_only_pending_git_objects"] = prior_result["artifact_only_pending_git_objects"]
        result["artifact_only_pending_git_manifest"] = prior_result["artifact_only_pending_git_manifest"]
        result["inherited_artifact_only_custody_unchanged"] = True
        persist()
        print("P196_INHERITED_ARTIFACT_ONLY_CUSTODY " +
              json.dumps({"objects": len(pending["objects"]), "new_raw_publication_copies": 0,
                          "manifest": pending_receipt}, sort_keys=True), flush=True)
        unchanged()

        if len(restored_rows) != 64:
            raise RuntimeError("Restored accepted closure is incomplete")
        accepted_modules = {p["module"] for p in M["providers"]}
        for provider in M["providers"]:
            if not set(provider["imports"]).issubset(accepted_modules | {"Std"}):
                raise RuntimeError("Accepted provider has an unbound import")
        result["accepted_providers"] = restored_rows
        persist()
        unchanged()

        rows = []
        available = {x["module"] for x in M["providers"]}
        for target in M["targets"]:
            source = get_blob(target["source"], target["module"].split(".")[-1] + "-source")
            audit = get_blob(target["audit"], target["module"].split(".")[-1] + "-audit")
            imports = re.findall(r"^import ([^\n]+)$", source.decode("utf-8"), re.MULTILINE)
            audit_imports = re.findall(r"^import ([^\n]+)$", audit.decode("utf-8"), re.MULTILINE)
            if imports != target["imports"] or not set(imports).issubset(available):
                raise RuntimeError("Target imports leave the authorized preceding closure")
            if audit_imports != target["audit_imports"] or audit_imports != [target["module"]]:
                raise RuntimeError("Imported audit has an unexpected dependency")
            module_path = pathlib.Path(*target["module"].split("."))
            source_path = src / module_path.with_suffix(".lean")
            source_path.parent.mkdir(parents=True, exist_ok=True)
            source_path.write_bytes(source)
            (out / "sources" / (target["module"] + ".lean")).write_bytes(source)
            audit_path = audits / (target["module"].split(".")[-1] + "Audit.lean")
            audit_path.write_bytes(audit)
            object_path = lib / module_path.with_suffix(".olean")
            object_path.parent.mkdir(parents=True, exist_ok=True)
            if target["native_mode"] == "AUDIT_ONLY_REUSE_PRIOR_COMPILE_REPLAY":
                if target["module"] != partial["module"] or object_path != resumed_object:
                    raise RuntimeError("Unexpected audit-only target")
                require_identity(file_identity(object_path), compiled_partial_pin, "frozen audit-only object")
            elif object_path.exists():
                raise RuntimeError("New target object already exists")
            protected.extend([(source_path, target["source"]), (audit_path, target["audit"])])
            rows.append((target, source_path, audit_path, object_path))
            available.add(target["module"])
        write_json(out / "FROZEN_TARGETS.json", M["targets"])

        version = command("lean-version", [lean_executable, "--version"]).decode().strip()
        if version != M["lean_version_exact"]:
            raise RuntimeError("Lean toolchain version/commit differs from the accepted run")
        sysroot = command("lean-prefix", [lean_executable, "--print-prefix"]).decode().strip()
        if pathlib.Path(sysroot).resolve(strict=True) != lean_root:
            raise RuntimeError("Shared executable reports an unexpected sysroot")
        if not pathlib.Path(sysroot, "lib", "lean", "Std.olean").is_file():
            raise RuntimeError("Pinned Lean toolchain lacks precompiled Std")
        result["lean_version"] = version
        result["lean_sysroot"] = sysroot
        result["runtime_observed"] = {
            "lean_executable": file_identity(pathlib.Path(sysroot, "bin", "lean")),
            "Std_object": file_identity(pathlib.Path(sysroot, "lib", "lean", "Std.olean")),
            "observed_at": now()}
        for kind in ("lean_executable", "Std_object"):
            require_identity(result["runtime_observed"][kind], M["runtime_pins"][kind],
                             "same accepted runtime " + kind)
        protected.append((pathlib.Path(sysroot, "lib", "lean", "Std.olean"),
                          M["runtime_pins"]["Std_object"]))
        native_env = {"LEAN_PATH": str(lib), "LEAN_SYSROOT": sysroot,
                      "PATH": str(lean_root / "bin") + os.pathsep + env.get("PATH", "")}
        for target, source_path, audit_path, object_path in rows:
            leaf = target["module"].split(".")[-1]
            unchanged()
            audit_only = target["native_mode"] == "AUDIT_ONLY_REUSE_PRIOR_COMPILE_REPLAY"
            if audit_only:
                compiled = file_identity(object_path)
                require_identity(compiled, compiled_partial_pin, "same prior G14 object before audit")
                preserved_compile = artifact_file("logs/" + leaf + "-compile.log").read_bytes()
                require_identity(identity(preserved_compile), partial_rows[0]["log"],
                                 "original successful G14 compile output")
                require_identity(file_identity(artifact_file("logs/" + leaf + "-official-replay.log")),
                                 partial_rows[1]["log"], "original successful G14 replay output")
                compile_axioms = axiom_observations(
                    preserved_compile, target["axiom_endpoints"], leaf + "-preserved-compile")
            else:
                compile_log = command(leaf + "-compile",
                    [lean_executable, "-o", object_path, str(source_path.relative_to(src))],
                    target=True, override=native_env)
                if not object_path.is_file():
                    raise RuntimeError("Successful compiler returned no object")
                compiled = file_identity(object_path)
                compile_axioms = axiom_observations(
                    compile_log, target["axiom_endpoints"], leaf + "-compile")
                unchanged()
                command(leaf + "-official-replay",
                        [executable, "--verbose", target["module"]],
                        target=True, override=native_env)
                require_identity(file_identity(object_path), compiled, "same replayed object")
            unchanged()
            audit_log = command(leaf + "-imported-audit",
                [lean_executable, audit_path], target=True, override=native_env)
            imported_axioms = axiom_observations(
                audit_log, target["axiom_endpoints"], leaf + "-imported-audit")
            require_identity(file_identity(object_path), compiled, "same imported object")
            unchanged()
            if imported_axioms != compile_axioms:
                raise RuntimeError("Compilation/import axiom observations differ")
            object_path.chmod(0o444)
            protected.append((object_path, compiled))
            row = {"module": target["module"], "source": target["source"],
                   "audit": target["audit"], "object": compiled,
                   "accepted_at": now(), "compile": "PASS", "official_replay": "PASS",
                   "imported_full_audit": "PASS", "observed_axioms": imported_axioms}
            row["stage_provenance"] = (
                {"mode": "AUDIT_ONLY_SAME_OBJECT", "prior_result": M["prior_run"]["exact_result_file"],
                 "compile": partial_rows[0], "official_replay": partial_rows[1],
                 "imported_full_audit": result["native_stages"][-1],
                 "completed_stage_repeats": 0}
                if audit_only else
                {"mode": "THREE_NEW_GATES",
                 "stages": result["native_stages"][-3:]})
            result["modules"].append(row)
            persist()
            print("P196_TARGET_ACCEPTANCE " + json.dumps(row, sort_keys=True), flush=True)
        unchanged()
        if [x["stage"] for x in result["native_stages"]] != M["remaining_native_stage_sequence"]:
            raise RuntimeError("Completed native sequence differs from its exact plan")
        result["status"] = "PASS_G14_AUDIT_ONLY_AND_NINE_MODULES"
        result["conjecture_status"] = "P196 remains unresolved. The conditional attachments and physical countermodels do not establish a global196 verdict."
    except BaseException as error:
        result["status"] = "FAILED_OR_INTERRUPTED"
        result["failure"] = {"type": type(error).__name__, "message": str(error),
                             "observed_at": now(), "automatic_retry": False}
        persist()
        raise
    finally:
        result["finished_at"] = now()
        persist()
        sums = {}
        for path in sorted(out.rglob("*")):
            if path.is_file() and path != out / "SHA256SUMS.json":
                sums[str(path.relative_to(out))] = file_identity(path)
        write_json(out / "SHA256SUMS.json", sums)
        print("P196_FINAL_RESULT " + json.dumps(result, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
