"use strict";
function checkReturnChainSourceInputs(files,H,U){
 const checks=[],C=(name,condition)=>checks.push({name,pass:!!condition}),same=(a,b)=>U.canonical(a)===U.canonical(b),P=JSON.parse(files["scope.json"]),I=JSON.parse(files["FULL_TYPE_INVENTORY.json"]),A=JSON.parse(files["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),M=JSON.parse(files["GIT_ORIGIN_CACHE_MANIFEST.json"]),B=JSON.parse(files["ORIGIN_CACHE_BINDING.json"]),prefix=files["prepare_next_history_gate.py"].match(/^SOURCE_PACKET="([^"]+)"/m)[1];
 C("fixed-three-targets",P.targets.length===3&&I.modules.length===3);C("fixed-fourteen-endpoints",P.targets.flatMap(t=>t.endpoints).length===14);
 C("fixed-nine-stages",P.new_native_stages===9);C("exact-retained124",P.old_module_count===124&&P.provider_union_count===124);
 C("current-data-status",B.schema==="p196-git-origin-cache-binding-v1"&&B.status==="ACTUAL_DATA_SNAPSHOT_BOUND");
 C("reader-asserts-actual-status",files["git_origin_cache.py"].includes('self.binding["status"] == "ACTUAL_DATA_SNAPSHOT_BOUND"'));
 C("current-cache-counts",B.address_count===490&&B.original_api_commit_count===109&&B.opaque_member_count===46);
 C("reader-cache-counts",files["git_origin_cache.py"].includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 490, 109, 46"));
 C("reader-current-prefix",files["git_origin_cache.py"].includes('CACHE_PREFIX = "'+prefix+'/origin-cache"')&&B.cache_prefix===prefix+"/origin-cache"&&M.cache_prefix===B.cache_prefix);
 C("helper-current-allowlist",A.schema==="p196-next-three-source-review-schema-allowlist-v1"&&files["source_review_contract.py"].includes('schemas["schema"] == "'+A.schema+'"')&&files["prepare_next_history_gate.py"].includes('schemas["schema"]=="'+A.schema+'"'));
 C("allowlist-standard-only",same(A.allowed,["p196-independent-source-api-review-v1"]));C("current-scope-unfrozen",P.source_commit===null&&P.activation_base===null&&P.root_control_review===null&&P.independent_control_review===null&&P.status==="PREPARED_CURRENT_CONTROLS_PENDING");
 for(let i=0;i<P.targets.length;i++){
  const t=P.targets[i],s=files[t.source_path.slice(prefix.length+1)],a=files[t.audit_path.slice(prefix.length+1)],r=JSON.parse(files[t.original_source_review.local_file]),x=U.extractNative119(s,a,t.module),inv=I.modules[i],label=t.module;
  C(label+":public-endpoint-order",same(x.public_names,t.endpoints));C(label+":report-endpoint-order",same(r.endpoints,t.endpoints));C(label+":inventory-endpoint-order",same(inv.endpoints,t.endpoints));
  C(label+":source-imports",same(s.split("\n").filter(l=>/^import /.test(l)).map(l=>l.slice(7).trim()),t.imports));C(label+":audit-import",same(a.split("\n").filter(l=>/^import /.test(l)).map(l=>l.slice(7).trim()),[t.module]));
  C(label+":review-status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false&&same(r.blockers,[]));
  C(label+":review-schema",r.schema===t.source_review_schema&&A.per_module[t.module]===r.schema&&r.schema==="p196-independent-source-api-review-v1");
  C(label+":reviewed-source",r.reviewed_commit===t.review_snapshot_commit&&A.reviewed_snapshot_commit_per_module[t.module]===t.review_snapshot_commit&&t.review_snapshot_commit===t.source_origin_commit&&same(t.review_snapshot_files,{}));
  C(label+":representation",t.source_review_representation==="standard-endpoint-maps-trimmed"&&A.representation_per_module[t.module]===t.source_review_representation);
  C(label+":exact-imported-type-count",Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length&&x.example_count===t.endpoints.length&&A.explicit_imported_types_representation_per_module[t.module]==="exact-count");
  C(label+":complete-audit-match-flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const role of ["source","audit"]){
   const text=role==="source"?s:a,actual=H(text),pin={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]},origin=t[role+"_origin_commit"],path=t[role+"_origin_path"],entry=r[role];
   C(label+":"+role+"-whole-pin",same(actual,pin));C(label+":"+role+"-report-entry",entry.commit===origin&&entry.path===path&&entry.bytes===pin.bytes&&entry.sha256===pin.sha256);
   const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];const values=aliases.filter(k=>k in r).map(k=>r[k]);if("commit"in entry)values.push(entry.commit);
   C(label+":"+role+"-all-origin-aliases",values.length>0&&values.every(v=>typeof v==="string"&&v===origin));const blobs=["git_blob","git_blob_sha1"].filter(k=>k in entry).map(k=>entry[k]);C(label+":"+role+"-all-git-aliases",blobs.length>0&&blobs.every(v=>v===pin.git_blob));
   const cached=M.entries.find(e=>e.original_commit===origin&&e.original_path===path);C(label+":"+role+"-cache",cached&&cached.expected.bytes===pin.bytes&&cached.expected.sha256===pin.sha256&&cached.expected.git_blob_sha1===pin.git_blob&&cached.content_kind==="utf8");
  }
  const reviewPin=H(files[t.original_source_review.local_file]);C(label+":whole-review-pin",["bytes","sha256","git_blob"].every(k=>reviewPin[k]===t.original_source_review[k]));const cacheReview=M.entries.find(e=>e.original_commit===t.original_source_review.commit&&e.original_path===t.original_source_review.path);C(label+":review-cache",cacheReview&&cacheReview.expected.git_blob_sha1===reviewPin.git_blob&&cacheReview.expected.sha256===reviewPin.sha256&&cacheReview.expected.bytes===reviewPin.bytes);
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){C(label+":"+map+"-report",same(x[map],r[map]));C(label+":"+map+"-inventory",same(x[map],inv[map]));}
  C(label+":caller-vector",same(x.argument_order,t.argument_order)&&same(x.argument_order,inv.argument_order));C(label+":caller-counts",same(x.explicit_argument_counts,t.explicit_argument_counts)&&same(x.explicit_argument_counts,inv.explicit_argument_counts));
  for(const endpoint of t.endpoints){const args=r.argument_order[endpoint];C(endpoint+":report-callers",same(typeof args==="string"?args.split(/\s+/):args,t.argument_order[endpoint])&&r.explicit_argument_counts[endpoint]===t.explicit_argument_counts[endpoint]);C(endpoint+":whole-trimmed-type",x.full_public_types[endpoint]===x.full_expanded_types[endpoint]);}
  const prints=text=>[...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);C(label+":source-print-commands",same(prints(s),t.source_axiom_commands));C(label+":source-print-resolution",same(prints(s).map(n=>n.includes(".")?n:t.module+"."+n),t.endpoints));C(label+":audit-print-commands",same(prints(a),t.endpoints)&&same(prints(a),t.audit_axiom_commands));
  C(label+":single-namespace",same([...s.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[t.module])&&same([...s.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[t.module]));
 }
 const failed=checks.filter(c=>!c.pass);return{schema:"p196-next-three-return-chain-current-api-and-schema-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Current ordinary source/API and schema binding checks only; no Lean, accepted-proof, old arithmetic census, original log, parser, archive, opaque body or ref operation."};
}
module.exports={checkReturnChainSourceInputs};
