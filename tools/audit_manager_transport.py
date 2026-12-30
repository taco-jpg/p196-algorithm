"""Exact frozen manager529/599 historical transport manifests.

These paths are individually content-bound, with original scope retained.
Validate every declared stored file and decoded original transport payload.
No archive material is admitted into the active Lean build here.
"""
import gzip
import hashlib
import io
import json
from pathlib import PurePosixPath
import re
import tarfile

PINS = {
  "research/checkpoints/manager529-all-clock-terminal/MANIFEST.json": [
    "68825bd2b70b2e50af28ad0bc4836a65ea818c52",
    "b106e2656211551b6c85fab4b8ed4d0fda134190913bbd9a77e629fb472de1c1",
    4576,
    19
  ],
  "research/checkpoints/manager529-earlier-history-age/MANIFEST.json": [
    "eda379c8b2eff1fdc60ece4f9d7f4ec11c778542",
    "ac28d435fcb9997a797f6ed206cb24167a0713c95bb753b04853e6742b2dacff",
    7471,
    16
  ],
  "research/checkpoints/manager529-earlier-history-join/MANIFEST.json": [
    "2f708b164e4e413acf8cfb35b2a4d0419b5caafc",
    "7906ee29a8bf12603c5b29d6cf14b55f214788da832ed8d0e48309209b8957fd",
    20314,
    49
  ],
  "research/checkpoints/manager529-earlier000-scalar-native/MANIFEST.json": [
    "d8f2c74b8bafff68b1acfc5857da5a3dc32286af",
    "f27e84d0c56821eb880e9de1a932a6e833d31d4433839a70c12a53fd258f66dc",
    9633,
    20
  ],
  "research/checkpoints/manager529-earlier001-raw/MANIFEST.json": [
    "9511e4c01c9671f86bd78fc5c30dbb14d43186ed",
    "4f77537b83aa6aa23a3991debf2abe0db1830fcb84fdcbe6a4b94e542f0d9d22",
    16379,
    41
  ],
  "research/checkpoints/manager529-earlier001-supplied/MANIFEST.json": [
    "93ee3d6d93c0448a9c84613c69630bf4595c450f",
    "4512c191dc4c6ba1a09e742156ab9ea8586ecf32ea837bc72870063866b6093e",
    7906,
    19
  ],
  "research/checkpoints/manager529-earlier001-third-native/MANIFEST.json": [
    "dfe6f2c9ebaab3376fddaa801ae046961e76f362",
    "83abde7b958d9d1cbb191657a921f5bcb40a37f8ab8371129e50e3205a413ae8",
    15632,
    33
  ],
  "research/checkpoints/manager529-earlier101-third/MANIFEST.json": [
    "616f4e7fe0fe4df3e68dc6713820c803713cc9f8",
    "cf108062cc9d4718eeea29dc4e9f94a20582c9339e78152efa582eea85d5aed3",
    11289,
    28
  ],
  "research/checkpoints/manager529-earlier101/MANIFEST.json": [
    "a564db7cb683343c8f506d7167954bf6ee41be33",
    "87f6b7276a29a34c59a68db18d467371838c8ed6c1845fd085acad22ea42a32e",
    34863,
    94
  ],
  "research/checkpoints/manager529-host-outage-recovery/MANIFEST.json": [
    "00924882491fd2bc29c4dae0dbc108afeab585fb",
    "46dfce2e32ca676d9a96d5d78cbb07d162e77cc5e4ee1760911dda0893b5f586",
    14280,
    33
  ],
  "research/checkpoints/manager529-host-outage-recovery/canonical-and-all-clock/MANIFEST.json": [
    "9a6ede3c01df83096d26e4af8b6ad58d92514532",
    "38838a86aaea98115e3d1c6ed1ad9cf9d8c029f6b085233b4bbe3bae0638d8d7",
    5845,
    17
  ],
  "research/checkpoints/manager529-host-restoration/MANIFEST.json": [
    "77c1c9b5a68db101c96a441d0c4693da768078cd",
    "94da6fbe676d0c707b8d34d3d1e0d516ccdeb85541e1d8ec91b4c461fed4f4d7",
    41366,
    147
  ],
  "research/checkpoints/manager529-joined-history-profiles/MANIFEST.json": [
    "f8dec412c4015f8121295a36abb2d370eb66d26f",
    "a8328931229cf2c573a4ad6ea1017754e05e11c14fe4f06c373e1727acc1bd13",
    10454,
    23
  ],
  "research/checkpoints/manager529-k3-mandatory-fields/MANIFEST.json": [
    "b7a93f9cea08b48bcae09b43c71c73ace95ab1d0",
    "14a7e899789bd9b7850beb76ed9f40d4fd4b2f246e582eb765ddd25ab64ff6a2",
    14940,
    32
  ],
  "research/checkpoints/manager529-mandatory-joined-profiles/AUTHOR_MANIFEST.json": [
    "1edf8fdb26870fbaf6d7c2a4f72514930da9f441",
    "e2f1c8aa5d40c333a03e827f27f9856af2dae3f3e1587fe4464240ef568e16b0",
    16866,
    36
  ],
  "research/checkpoints/manager529-mandatory-joined-profiles/MANIFEST.json": [
    "99207f7927abfe0834e5c0c82664ee6dbb64aff2",
    "c0547fd9ce764dbcd5b2892b14138a271d36940bef3df5bfec0707dbac52db22",
    17780,
    38
  ],
  "research/checkpoints/manager529-terminal-general-actual/MANIFEST.json": [
    "5779afaa9fbcaf0cb04a8842e785da17d78c694c",
    "2d4bef2fce5fc96ad0cac5190fa0e73379282d95fa3609162615a1e70d21b9f9",
    15466,
    33
  ],
  "research/checkpoints/manager529-terminal-general-actual/PRE_OUTAGE_STAGE_MANIFEST.json": [
    "e6e3064d262756ee1e2d8303361902e5b6e4554d",
    "5cc91eddd6f8f3cb670b92e1569624b639d178814b5b4286647f525a9b9037d0",
    15323,
    33
  ],
  "research/checkpoints/manager529-terminal-general/MANIFEST.json": [
    "44e5dfe4d20b00bcd31cd25c7b834f2fe526650a",
    "0fc2da7d7279b6bf4a36782ec956f219d0bdee50f37e4116b12a31bd1754eb59",
    8235,
    18
  ],
  "research/checkpoints/manager529-terminal-tail-head/MANIFEST.json": [
    "a8c900d2691960832a4acad45112e3c566cfa14e",
    "477e089615f656c9a18f9b9efb63a6553faf2e750f6210f6812ca52d3ea82bce",
    18457,
    52
  ],
  "research/checkpoints/manager529-terminal-ten-second/MANIFEST.json": [
    "5754646fdd7e5e26c19aab22bb43c167b0dff2b4",
    "dda9f520cf30fabafc91b3e3c7ed32cd9ca7dfc3dfc99415a70ce65989a7c6b3",
    8647,
    19
  ],
  "research/checkpoints/manager599-cn-incoming-source-recovery/MANIFEST.json": [
    "737d04464c308eabbbd5ea438a2e2dab551e9283",
    "74f50034ed6ca478f4914dbdbf52a6dd66775e270797e11199c369331a91c08b",
    9031,
    29
  ],
  "research/checkpoints/manager599-cn-language-recovered/MANIFEST.json": [
    "e59358aaa2f20ed799d1c85ad3ba3334158fee13",
    "077ae24c5b77571b4dc7ad46a33216f23963aca64de0032b9172bd4f642995e5",
    10608,
    37
  ],
  "research/checkpoints/manager599-cn-physical-actual/MANIFEST.json": [
    "082b59c7bedf65ecb1d87b81bb7ae1243ceb109d",
    "ae3105d3c3c7858c1e6159fc1603e566ea2da3fc66b2f4e3395fdbabb6e985fc",
    8096,
    30
  ],
  "research/checkpoints/manager599-direct196-native-fallback/MANIFEST.json": [
    "1baa4b975ddb257bf23ee10afb51880eb8841398",
    "e1ca6f622873dbd1239b22d67a64cdeb0b7f186339f8d85b593f1e2b61900b99",
    1237,
    4
  ],
  "research/checkpoints/manager599-earlier000-actual-native/MANIFEST.json": [
    "ba9c8c9c8f29552f98aeb51d3db8bd09a96722fc",
    "8a7aefbb7b6af616b67afa02beccb882c46fb84b2810ddd60f34972392c2fb21",
    5689,
    25
  ],
  "research/checkpoints/manager599-earlier000-native-chain/MANIFEST.json": [
    "21621f009c4b77e565325e926b5bf8c8fed1d809",
    "801af1977a4cf08caa854597e902c12d8e5a05043dc01b76180800933f574299",
    25733,
    90
  ],
  "research/checkpoints/manager599-earlier000-third-native/MANIFEST.json": [
    "6fde12cb463212cb9792b320dc784c4e82cdeff2",
    "47d3b05bb1d449d06a1df2f7b4f77f52b14e367afb3375938315c7ef9ebc89de",
    5697,
    25
  ],
  "research/checkpoints/manager599-earlier100-prefix1072/MANIFEST.json": [
    "ddf08eb4f689e4507eab1683c711a0c83ccd64ed",
    "d94932fced2dd636cf7ad7d238576c061e30829a7b706394c7d52ceea67f9c92",
    7460,
    25
  ],
  "research/checkpoints/manager599-earlier100-prefix1072/ORIGINAL_STAGING_MANIFEST.json": [
    "9523a08e42fd0396c6ac04279cb38af5b71d16b2",
    "707a1c181e772b30c4c7e8b5fb8923dc03a0ba793fd575db633ec532b8e7f258",
    3045,
    20
  ],
  "research/checkpoints/manager599-earlier100-prefix5311/MANIFEST.json": [
    "b06d28ec7387cca9371a03b2700364920a17acf3",
    "5e34ac58ae893432e026c96fd51247ef0068731d899011d6d8811600fc0ed3f8",
    3729,
    25
  ],
  "research/checkpoints/manager599-earlier100-u18-physical-witness/MANIFEST.json": [
    "653fd75c4b7aeabde1a19b52b5b2497ca0ed5a4e",
    "8b86d2c113bef476b710b6c4b793212dd05800c436e930d6d377eb07058bf644",
    3531,
    23
  ],
  "research/checkpoints/manager599-explicit-seed-mod99-phase/MANIFEST.json": [
    "18ac6101c46dee292fef52b6ec990249e59512e2",
    "b6f8c27dc54cd4719b5b9f6f907b976a7fcf640b395ec67141f8629311a7045f",
    11846,
    40
  ],
  "research/checkpoints/manager599-explicit-u18-family-phase-join/MANIFEST.json": [
    "a597265aff956b13bf4a2d852f7286372bab4ba4",
    "ae54dc38a18d1e8727ac8a1e7274d0b4654ce7370eb5993134f4de39de6a912d",
    7060,
    23
  ],
  "research/checkpoints/manager599-g-family-no-predecessor/MANIFEST.json": [
    "8ec9a73857eea80a7ad7cdf683a4eb5bcf9452bb",
    "67fa3d77c672fdcacf777e3b5eb74b5793e61ae0afb3a304ad4cf94167f6a56c",
    9962,
    31
  ],
  "research/checkpoints/manager599-observed-u18-prefix-census/MANIFEST.json": [
    "60d150aec39aebf800657fb067b1aaf357129382",
    "377ecce6be726b5905b7e25f88d7f955045ea179b76e4d16215e85d3f7792a8c",
    2080,
    8
  ],
  "research/checkpoints/manager599-u18-binary-pullback/MANIFEST.json": [
    "628db2ef30ad411832e60033b582366b40cb04df",
    "558e37db6b87f4997c0ae9a8cfd7f2b912464b5f95761b23048703e19ecd09f6",
    27931,
    94
  ],
  "research/checkpoints/manager599-u18-explicit-seed-incomplete/MANIFEST.json": [
    "d9179b8f351b8aedf90f611a299f668eb940f1d1",
    "01a01f87073c19cc041cfc1df31959df0f22c0bcb92a62b89a13bdc3bd95f976",
    1884,
    7
  ],
  "research/checkpoints/manager599-u18-family-no-predecessor/MANIFEST.json": [
    "f66dd00f57dc90804faa0689c1f3e2c297b2fe6e",
    "d24cef347bc4a3fd7aa23a80fd69ceabfa9143a3fc28c25788c3177f4b2c6158",
    10006,
    29
  ],
  "research/checkpoints/manager599-u18-four-ancestor-cover/MANIFEST.json": [
    "ce97bb41d52d3a00de2748b7e9be7b6375352fc6",
    "67e8919ed9819025da885e9a3572eee383a9baf80f1aa96ed7642c49d92b4165",
    16982,
    57
  ],
  "research/checkpoints/manager599-u18-four-inverse-language/MANIFEST.json": [
    "a4f333369c141069ecdb8ccfe06847449bd7e2d0",
    "78da1c3a79246f83ebacba8ed4dd2431c8ecbb2a1a0ef14ffc497f5c643a1871",
    13554,
    45
  ],
  "research/checkpoints/manager599-u18-seed-phase-incomplete/MANIFEST.json": [
    "e2af8ddb6cdc2f26ad0e21f58065475d33650367",
    "18f2cd9d6e10dd56403ac5281d65b1c7210bd26992a14581eae06eb6b41bc069",
    2256,
    9
  ],
  "research/checkpoints/manager599-u18-ten-ancestor-family/MANIFEST.json": [
    "a1f328ab686ee4199be1040742459f2ffeeb94dd",
    "052fe067ce944e48b4dfbcd1b5efe33e98744914fea9019b98c4691aa57140ee",
    9278,
    30
  ],
  "research/checkpoints/manager599-u18-ten-ancestor-phase-width/MANIFEST.json": [
    "a0ec649e71a9d979ec83d19976e1d77766e221c0",
    "6f9d13f856aaa0a764eaf583e54294b5950297bc761d0384588852944ec7adbd",
    19674,
    64
  ],
  "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/OWNER_MANIFEST.json": [
    "0dc3079836320b4e0433adcc9b8a4b5493f4f484",
    "b6eab60cc8a0c7adfff4db1cd27cab9d15eb5902b30ae87458082d6dee6428ca",
    3631,
    11
  ],
  "research/checkpoints/manager599-u18-unbounded-width-family/MANIFEST.json": [
    "1bdf33089b9313b18f49262ef4c6e8c20e3fc09f",
    "d7a44946deaa58b4cafd0f8bdecf8e3be2bc0c03b808865abc46aba89c3a15fb",
    18449,
    58
  ]
}
ALIASES = {
  "research/checkpoints/manager529-mandatory-joined-profiles/AUTHOR_MANIFEST.json": {
    "research/checkpoints/manager529-mandatory-joined-profiles/JoinedMandatoryAudit.lean": "research/checkpoints/manager529-mandatory-joined-profiles/JoinedMandatoryAudit.lean.in",
    "research/checkpoints/manager529-mandatory-joined-profiles/P196/Direct196Nongrowth/OriginalK3JoinedProfiles.lean": "research/checkpoints/manager529-mandatory-joined-profiles/P196/Direct196Nongrowth/OriginalK3JoinedProfiles.lean.in",
    "research/checkpoints/manager529-mandatory-joined-profiles/P196/Direct196Nongrowth/OriginalK3TerminalThirdProfiles.lean": "research/checkpoints/manager529-mandatory-joined-profiles/P196/Direct196Nongrowth/OriginalK3TerminalThirdProfiles.lean.in"
  },
  "research/checkpoints/manager529-terminal-general-actual/PRE_OUTAGE_STAGE_MANIFEST.json": {
    "research/checkpoints/manager529-terminal-general-actual/ActualGeneralAudit.lean": "research/checkpoints/manager529-terminal-general-actual/ActualGeneralAudit.lean.in",
    "research/checkpoints/manager529-terminal-general-actual/P196/Direct196Nongrowth/TerminalNineThirdActual196.lean": "research/checkpoints/manager529-terminal-general-actual/P196/Direct196Nongrowth/TerminalNineThirdActual196.lean.in",
    "research/checkpoints/manager529-terminal-general-actual/inputs/general_provider/GeneralAudit.lean": "research/checkpoints/manager529-terminal-general-actual/inputs/general_provider/GeneralAudit.lean.in"
  },
  "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/OWNER_MANIFEST.json": {
    "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/diagnostics/PrivateNamesQuery.lean.in": "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/PrivateNamesQuery.lean.in",
    "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/diagnostics/PrivateNamesQuery02.lean.in": "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/PrivateNamesQuery02.lean.in",
    "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/diagnostics/PrivateNamesQuery03.lean.in": "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/PrivateNamesQuery03.lean.in",
    "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/diagnostics/PrivateNamesQuery04.lean.in": "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/PrivateNamesQuery04.lean.in",
    "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/diagnostics/query01.json": "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/query01.json",
    "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/diagnostics/query02.json": "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/query02.json",
    "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/diagnostics/query03.json": "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/query03.json",
    "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/diagnostics/query04.json": "research/checkpoints/manager599-u18-ten-ancestor-phase-width/review639-private-reuse/query04.json"
  }
}
CENSUS = "research/checkpoints/manager599-observed-u18-prefix-census/MANIFEST.json"


def ident(raw):
    return (hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            hashlib.sha256(raw).hexdigest(),len(raw))


def require(condition,message):
    if not condition:
        raise ValueError(message)


def relative(p):
    return (isinstance(p,str) and bool(p) and not PurePosixPath(p).is_absolute()
            and ".." not in PurePosixPath(p).parts and PurePosixPath(p).as_posix()==p)


def archive_members(root,name,value):
    info=value["source_archive"]
    path=root/PurePosixPath(name).parent/"u18_exact_packet.tar.gz"
    raw=path.read_bytes()
    require(ident(raw)==(info["git_blob"],info["sha256"],info["bytes"]), "frozen census archive identity differs")
    result={}
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:gz") as archive:
        for member in archive:
            require(member.isfile() and relative(member.name) and member.name not in result,
                    "unsafe, duplicate or nonfile census archive member")
            result[member.name]=archive.extractfile(member).read()
    require(set(result)=={r["path"] for r in value["files"]},"exact census archive coverage differs")
    for row in value["files"]:
        git,digest,_=ident(result[row["path"]])
        require((git,digest)==(row["git_blob"],row["sha256"]),"census archive member differs")
    return result,path.relative_to(root).as_posix()


def inspect(name,value,rows,*,check,root):
    if name not in PINS:
        return None
    schema="exact pinned historical manager source/evidence transport"
    try:
        path=root/name
        require(path.is_file() and not path.is_symlink(),"missing frozen manager manifest")
        raw=path.read_bytes()
        pin=PINS[name]
        require(ident(raw)==tuple(pin[:3]) and json.loads(raw)==value,"frozen manager manifest differs")
        specs=[]
        if isinstance(value,list):
            specs.append((value,"path",False))
        else:
            if "original_files" in value:
                specs.append((value["original_files"],"checkpoint_path",True))
            if "publication_files" in value:
                specs.append((value["publication_files"],"path",False))
            if isinstance(value.get("files"),list):
                specs.append((value["files"],"path",False))
        require(sum(len(seq) for seq,_,_ in specs)==pin[3],"manifest row coverage differs")
        parent=PurePosixPath(name).parent
        used_aliases=set()
        archived=None
        if name==CENSUS:
            require(value["status"]=="SOURCE_ONLY_COMPUTATIONAL_DIAGNOSTIC" and
                    value["native"]["compile"]==value["native"]["replay"]==value["native"]["audit"]=="NOT_RUN",
                    "census original status differs")
            archived,archive_path=archive_members(root,name,value)
        count=0
        for seq,key,original in specs:
            require(len({r[key] for r in seq})==len(seq),"duplicate manifest entry")
            for row in seq:
                declared=row[key]
                require(relative(declared),"unsafe relative source path")
                initial=(declared if declared.startswith(("research/checkpoints/","lean/","docs/","results/","reports/","calculation/","tools/"))
                         else (parent/declared).as_posix())
                target=ALIASES.get(name,{}).get(initial,initial)
                if initial!=target:
                    used_aliases.add(initial)
                expected=(row.get("stored_sha256",row.get("sha256")) if original else row.get("sha256"))
                size=(row.get("stored_bytes",row.get("bytes")) if original else row.get("bytes"))
                git_id=row.get("stored_git_blob") or row.get("git_blob") or row.get("sha")
                require(isinstance(expected,str) and re.fullmatch(r"[0-9a-f]{64}",expected)
                        and (size is None or type(size) is int and size>=0)
                        and (git_id is None or isinstance(git_id,str) and re.fullmatch(r"[0-9a-f]{40}",git_id)),
                        "malformed stored source identity")
                actual=root/target
                if name==CENSUS and declared!="ObservedU18Prefix.lean.in":
                    require(not actual.exists(),"unexpected loose census member; re-review archive layout")
                    b=archived[declared]
                    g,h,n=ident(b)
                    require(h==expected and (size is None or size==n) and (git_id is None or git_id==g),"archive member identity differs")
                    rows.append({"manifest":name,"declared_path":declared,"resolved_path":archive_path+"!"+declared,
                                 "role":"historical-census-archive-member","expected_sha256":expected,"actual_sha256":h,
                                 "bytes":n,"status":"verified-historical-archive-member",
                                 "detail":"Exact member of retained source-only diagnostic archive; no execution or proof acceptance."})
                    count+=1
                    continue
                require(actual.is_file() and not actual.is_symlink(),"missing retained payload "+target)
                b=actual.read_bytes()
                g,h,n=ident(b)
                require(h==expected and (size is None or size==n) and (git_id is None or git_id==g),
                        "tracked payload identity differs: "+target)
                if original:
                    storage=row.get("storage","raw")
                    require(storage in ("gzip","exact","raw","literal"),"unexpected original transport encoding")
                    decoded=gzip.decompress(b) if storage=="gzip" else b
                    a,c,z=ident(decoded)
                    require(c==row.get("original_sha256",expected) and z==row.get("original_bytes",size)
                            and (not row.get("original_git_blob") or a==row["original_git_blob"]),
                            "decoded original payload identity differs: "+target)
                check(name,target,expected,size,historical=initial if initial!=target else None,
                      role="transported-file",expected_git_blob=git_id)
                rows[-1]["role"]="historical-manager-transport-payload"
                count+=1
        require(count==pin[3] and used_aliases==set(ALIASES.get(name,{})),"historical alias or row coverage differs")
        return {"path":name,"schema":schema,"status":"inspected","payload_records":count,
                "historical_aliases":len(used_aliases),
                "note":"All retained and decoded-original byte identities checked; original accepted, failed, source-only and partial statuses remain unchanged."}
    except (ValueError,KeyError,TypeError,OSError,EOFError,tarfile.TarError) as error:
        return {"path":name,"schema":schema,"status":"needs-schema-review","errors":[str(error)]}
