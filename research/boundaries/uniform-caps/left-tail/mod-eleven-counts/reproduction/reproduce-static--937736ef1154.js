function reproduceCurrentStaticPacket(texts) {
  const expected={
  "hash_helper": {
    "bytes": 3299,
    "sha256": "e218aa0396e8099bd1f21ecf649a48590a166691cae10539e0ca56c3d7abdfa0",
    "git_blob": "138cd412162dc869ec4314023119e23dec9bac77"
  },
  "basis_controller": {
    "bytes": 111904,
    "sha256": "f9267c859ed680207115d71f7adc5247946325718214b200a7304a7f3b20a3bc",
    "git_blob": "5f3c8efd1ff73f9596b14e88bc1c140b898a8033"
  },
  "basis_manifest": {
    "bytes": 50662,
    "sha256": "d528718dd83d49c3c1736a36297cd07e42986915c01cca5c7bc26b5ec99c77c4",
    "git_blob": "432125550fecb803d6017bd0ede996ace8f9f1d4"
  },
  "controller": {
    "bytes": 176145,
    "sha256": "4b4154eeaaf793e97c942fd6420f8d37054e0e774fa843c1423dac6c5c043c8a",
    "git_blob": "660fd27b5d626514b6889f6c03c4990559a82227"
  },
  "delta": {
    "bytes": 159685,
    "sha256": "b40ba9ac46d6aaa88f0a4dbce2df59b565e5694f7aadfb69f143434a985b7341",
    "git_blob": "16bef5e2f1d6dd8389bc50a4d11b8cf4dc67a244"
  },
  "catalog": {
    "bytes": 59674,
    "sha256": "9c2cc1f413f67a915d4953c23381e83a9c7b745aadf1e2f666bed7aa2b011ad8",
    "git_blob": "c1ed38504a12bbf3dd6e4fca1fe35912fe14ae28"
  },
  "providers": {
    "bytes": 126545,
    "sha256": "f2be57e3f4290232572dceaad8a94458049b53ab6a1f01cc92081f5f46397d25",
    "git_blob": "68acd8cab0f9b87b3ed32d3a9df09a4565aecf00"
  },
  "history_providers": {
    "bytes": 6742,
    "sha256": "60a67904c3630ef79f877347d99fb1896fcbd2ec857b452d661c8a2f2ce20998",
    "git_blob": "4f4f0b6f84fc51910c789e933584f04ac27e139b"
  },
  "budget": {
    "bytes": 34815,
    "sha256": "985ec0666c1623c3a87e5b18f72efaf2626a6fbdb030c4772af35db581c70b10",
    "git_blob": "2ed02da948090d775bb2acf724c63dd60e1df641"
  },
  "budget_builder": {
    "bytes": 3927,
    "sha256": "3ede3da1ebcb8b0a37957d0093d1af8b4b4e71321f177135f1e9ae8fabd42fc8",
    "git_blob": "775991d4ab7ed760157d42b1896bbfde91e8056e"
  },
  "mod11_policy": {
    "bytes": 11485,
    "sha256": "747cd128339f29d6c06bc0e28d39de2d88cb2111b422a679194e62d8279cf18b",
    "git_blob": "e4d9f36fd49c9af3f67dd02fcf06f72ecc2f9e34"
  },
  "history_helper": {
    "bytes": 16530,
    "sha256": "7eaf43548d7e9397b52d00390a364290f42b03981ed4eba06961d9425b95a975",
    "git_blob": "6d8476a7cb5105012ae5d0979d486b47bb96318b"
  },
  "mod11_validator": {
    "bytes": 26659,
    "sha256": "ec4ac124f764c7e95e50da6885da895d30ea48824193bb8c467ff7804ce52da4",
    "git_blob": "8afb18a1355079278be407d36bc8a69d08ebd73e"
  },
  "renderer": {
    "bytes": 8185,
    "sha256": "6098584fb1b0a33554361de89b2ca9d3b5cc085b8c253ee759b7488203f4fb0d",
    "git_blob": "41b28d3ee49920b2ea104e2b427f34d8243465fd"
  },
  "fixture_code": {
    "bytes": 6927,
    "sha256": "62bfc077978124f801151974b743da54877658b06b1e4e5e84f50bdb97d15eaa",
    "git_blob": "a3fdf53df5fb8e010f138d5eb66052379f7aa85a"
  },
  "workflow": {
    "bytes": 3042,
    "sha256": "0cbcdf5528013f34e171cbcdd3a8bded82003cb8d34455c873fe47a6493a1816",
    "git_blob": "3621cd462f63011608db9f0a3d113e1c1a508593"
  },
  "action": {
    "bytes": 297,
    "sha256": "db3c0fa893750d112d0a22ba63b8d34515002ff1234e5092d636b947c95474ff",
    "git_blob": "af29581b88f675cbe2e0e548b1bde401d890ecf0"
  },
  "review_code": {
    "bytes": 10041,
    "sha256": "8cd8ce67ad9c0c95d7a5a2bde6cdbc3092723ad208c200f8f1f31ba08378131d",
    "git_blob": "617377b746b42aabf56762d04ed53cbee60e77d3"
  },
  "history_helper_checker": {
    "bytes": 26990,
    "sha256": "ace94dd6e238fd5ce162d4c799fea51901a5d22688851bee5dff3c6de2d2e875",
    "git_blob": "d537e2bb10e3db7618a4e7de4b3947314ab9fc1b"
  }
};
  for (const role of Object.keys(expected)) if (typeof texts[role] !== "string") throw Error("Missing full text: "+role);
  const H=Function(texts.hash_helper+";return {id:s=>({...fileIdentity(s),git_blob:gitBlobSha(s)})};")();
  const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  for (const [role,pin] of Object.entries(expected)) if (!same(H.id(texts[role]),pin)) throw Error("Identity mismatch: "+role);
  const json=r=>JSON.parse(texts[r]),P=json("providers"),base=json("basis_manifest");
  const input={
    base_controller:texts.basis_controller,controller:texts.controller,
    delta:json("delta"),catalog:json("catalog"),providers:P,old_providers:json("history_providers"),
    manifest:JSON.parse(texts.manifest),base_manifest:base,budget:json("budget"),
    make_budget:Function("return "+texts.budget_builder)(),
    mod11_policy:json("mod11_policy"),history_helper:texts.history_helper,mod11_helper:texts.mod11_validator,
    catalog_text:texts.catalog,provider_text:texts.providers,renderer_code:texts.renderer,
    fixture_code:texts.fixture_code,workflow:texts.workflow,action:texts.action
  };
  const manifestPin={"bytes":59081,"sha256":"9220dd21d8fbf43de1e06816b070f0f953488aa184abc5873b12aa20af33d63a","git_blob":"9e9805cb22d3853d0d44430322ad42dcca652c59"};
  if (typeof texts.manifest!=="string"||!same(H.id(texts.manifest),manifestPin)) throw Error("Prepared manifest differs");
  const assembled=Function("return "+texts.review_code)()(input,H.id);
  const historyInput={
    spec:P.compiled_proof_providers[1],pins:P.accepted_history_evidence_pins,providers:P,
    mod11Validated:true,mod11Spec:P.compiled_proof_providers[0],
    allowedAxioms:base.allowed_axioms,standardCatalog:base.standard_object_catalog,
    copyRuntime:P.runtime,leanSha:base.runtime.lean_binary_sha256
  };
  const history=Function("return "+texts.history_helper_checker)()(historyInput,texts.history_helper);
  const resultPins={assembled:{"bytes":115332,"sha256":"0e5273e5c88144b4a798366487aa3fb292d76d9ec74b553ef637e041f2abb348","git_blob":"49bcaf92451fb270992a5e7989b69453d949188e"},history:{"bytes":29590,"sha256":"79b3270d046340c7fc420125ef4b89fefee13d5e2708b698b3fd763a4797f3a2","git_blob":"3d338c5c3be53b64da745d90f9015b80e1527be5"}};
  const outputs={assembled,history};
  for (const [role,value] of Object.entries(outputs)) if (!same(H.id(JSON.stringify(value,null,2)+"\n"),resultPins[role])) throw Error("Reproduced report differs: "+role);
  return {status:"EXACT_STATIC_REPORTS_REPRODUCED",assembled_comparisons:assembled.comparison_count,assembled_topics:assembled.topic_count,assembled_negative_fixtures:assembled.negative_count,history_checks:history.count,outputs:resultPins,native_processes:0,network_requests:0,source_entries:0};
}
