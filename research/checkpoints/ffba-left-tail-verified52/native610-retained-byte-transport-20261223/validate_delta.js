
const checks=[];
function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const C=inputs.original,F=inputs.current,D=JSON.parse(F["copy226_delta.json"]),S=JSON.parse(F["copy226_spec.json"]),R=JSON.parse(F["required_accepted_pairs.json"]),O=JSON.parse(C["copy225_spec.json"]),OR=JSON.parse(C["required_accepted_pairs.json"]),I=JSON.parse(F["accepted514_source_object_index.json"]),Core=JSON.parse(F["core607.json"]),M=JSON.parse(F["copy_input_manifest.json"]);
let inverse=F["copy_original38_226.py"];
for(const r of [...D.script_replacements].reverse()){
 check("one exact replacement "+r.before,inverse.split(r.after).length-1===1);
 inverse=inverse.replace(r.after,r.before);
}
check("fourteen count/name/binding replacements",D.script_replacements.length===14);
check("complete source inverse",inverse===C["copy_original38_225.py"]);
check("six fixed execution inputs",M.files.length===6);
for(const r of M.files){check("bytes "+r.path,H.utf8(F[r.path]).length===r.bytes);check("SHA256 "+r.path,H.sha256(F[r.path])===r.sha256);check("Git "+r.path,H.gitBlobOfText(F[r.path],H.utf8)===r.git_blob);}
for(const path of ["core607.json","accepted514_source_object_index.json","historical_inventory_downloader.py"])
 check("complete unchanged provider input "+path,F[path]===C[path]);
check("same original archive identity",same(S.artifact,O.artifact));
check("same original ZIP bytes/hash",S.artifact.size_in_bytes===200608910&&S.artifact.sha256==="8e2657ed0dc78e2faa7cdc772889ed962d2eacfbdf8ea6abc88e14022a366c96");
check("exact226 count",S.pair_count===226&&S.pairs.length===226);
check("exact historical245 count",R.pair_count===245&&R.pairs.length===245);
check("required filtered rows equal spec",same(R.pairs.filter(p=>p.accepted_append_order<=514),S.pairs));
const added=S.pairs.filter(p=>!O.pairs.some(o=>o.module===p.module));
check("one added pair",added.length===1);
check("added accepted300",added[0].accepted_append_order===300&&added[0].module==="P196.UniformCapLeftTailDynamics.ShiftedNinePrefix");
check("all225 old rows literal",same(S.pairs.filter(p=>p.module!==added[0].module),O.pairs));
check("all244 old provider rows literal",same(R.pairs.filter(p=>p.module!==added[0].module),OR.pairs));
check("same legacy post514 rows",same(R.pairs.filter(p=>p.accepted_append_order>514),OR.pairs.filter(p=>p.accepted_append_order>514)));
const authority=Core.pairs[299],row=I.pairs.find(p=>p.module===added[0].module);
for(const key of ["module","source_sha256","object_sha256","imports"])
 check("exact accepted300 "+key,same(added[0][key],authority[key]));
check("exact300 source path",row.source.member==="new_proof_gate/lean/P196/UniformCapLeftTailDynamics/ShiftedNinePrefix.lean");
check("exact300 object path",row.object.member==="new_proof_gate/lean/P196/UniformCapLeftTailDynamics/ShiftedNinePrefix.olean");
check("exact300 source bytes",row.source.bytes===4207);
check("exact300 object bytes",row.object.bytes===283672);
check("exact300 source CRC",row.source.crc32===915051650);
check("exact300 object CRC",row.object.crc32===2256662281);
check("exact300 source hash",row.source.sha256===authority.source_sha256);
check("exact300 object hash",row.object.sha256===authority.object_sha256);
check("source relative path",added[0].source_relative===row.source.member.slice("new_proof_gate/lean/".length));
check("object relative path",added[0].object_relative===row.object.member.slice("new_proof_gate/lean/".length));
check("new source pin",F["copy_original38_226.py"].includes('SPEC_SHA = "'+H.sha256(F["copy226_spec.json"])+'"'));
check("new required pin",F["copy_original38_226.py"].includes('REQUIRED_SHA = "'+H.sha256(F["required_accepted_pairs.json"])+'"'));
const emitted=new Set();for(const p of S.pairs){check("unique selected module "+p.module,!emitted.has(p.module));check("ordered selected dependencies "+p.module,p.imports.filter(x=>x.startsWith("P196.")).every(x=>emitted.has(x)));emitted.add(p.module);}
const closure=JSON.parse(F["accepted82_closure.json"]);
check("current609 target authority",closure.authority.accepted_count===609&&closure.authority.core_sha256==="e918f9369ffbe3dbfcf2fe690f8ca42876780e941760404566bc251055589245");
check("all82 included in226",closure.pairs.length===82&&closure.pairs.every(p=>emitted.has(p.module)));
check("max ordinal445",Math.max(...closure.pairs.map(p=>p.accepted_ordinal))===445);
check("historical provider authority607",Core.accepted_count===607&&S.accepted_count_unchanged===607);
check("single root guard retained",F["copy_original38_226.py"].includes('require(path.anchor == "/", "Local path must use one POSIX root")'));
const indexed=new Map(I.pairs.map(p=>[p.module,p]));let total=0,oldTotal=0;for(const p of S.pairs){const m=indexed.get(p.module);total+=m.source.bytes+m.object.bytes;}for(const p of O.pairs){const m=indexed.get(p.module);oldTotal+=m.source.bytes+m.object.bytes;}
check("exact extra287879 bytes",total-oldTotal===287879);
check("unchanged total cap sufficient",total<=512*1024*1024);
let ci=F["ci_copy_step.yml.txt"];for(const r of [...D.ci_fragment_replacements].reverse()){check("exact CI successor span "+r.before,ci.split(r.after).length-1===1);ci=ci.replace(r.after,r.before);}
check("complete CI inverse",ci===C["ci_copy_step.yml.txt"]);
check("input manifest fixed in fragment",F["ci_copy_step.yml.txt"].includes(H.sha256(F["copy_input_manifest.json"])));
check("only inactive fragment",!Object.keys(F).some(p=>p.startsWith(".github/")));
return {schema:"p196-copy226-minimal-delta-data-validation/v1",status:"PASS_SOURCE_DATA_ONLY",checks_count:checks.length,checks,selected_pairs:226,selected_members:452,selected_uncompressed_bytes:total,previous_uncompressed_bytes:oldTotal,added_uncompressed_bytes:total-oldTotal,python_execution:false,native_calls:0,object_or_archive_reads:0,activation:false};
