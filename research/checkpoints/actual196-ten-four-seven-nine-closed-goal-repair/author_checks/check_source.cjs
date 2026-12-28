"use strict";
const typeTools=(()=>{const module={exports:{}};
function declarations(body){
 const m=[...body.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)];
 return m.map((x,i)=>{let s=body.slice(x.index,i+1<m.length?m[i+1].index:body.length);
 s=s.split(/\n(?:\/--|\/-!|end |#print )/)[0].trimEnd();
 return {name:x[3],private:!!x[1],kind:x[2],text:s};});
}
function extract(body,audit,moduleName){
 const out={endpoints:[],full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{}};
 const publicMatches=[...body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)];
 const examples=[...audit.matchAll(/^example\b/gm)];
 if(publicMatches.length!==examples.length)throw Error("Public/example count mismatch");
 publicMatches.forEach((m,i)=>{
  const name=moduleName+"."+m[1],raw=body.slice(m.index+m[0].length,body.indexOf(":=",m.index));
  const em=examples[i],eraw=audit.slice(em.index+em[0].length,audit.indexOf(":=",em.index));
  const eb=audit.slice(audit.indexOf(":=",em.index),i+1<examples.length?examples[i+1].index:audit.indexOf("#print",em.index));
  const call=eb.match(/\bexact\s+([A-Za-z0-9_.]+)\s+([^\n]+)/);
  const args=[...raw.matchAll(/\(([A-Za-z0-9_ ]+)\s*:/g)].flatMap(v=>v[1].trim().split(/\s+/));
  out.endpoints.push(name);out.raw_public_types[name]=raw;out.raw_expanded_types[name]=eraw;
  out.full_public_types[name]=raw.trim();out.full_expanded_types[name]=eraw.trim();
  out.argument_order[name]=args;out.explicit_argument_counts[name]=args.length;
  out.calls[name]=call?{name:call[1],args:call[2].trim().split(/\s+/)}:null;
 });return out;
}
module.exports={declarations,extract};

return module.exports;})();
function run(records,H){
 const checks=[],ck=(id,ok)=>checks.push({id,ok:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const byId=Object.fromEntries(records.map(r=>[r.id,r]));const get=id=>{if(!byId[id])throw Error("Missing "+id);return byId[id].content;};
 for(const r of records){const p=H(r.content);ck("input-pin:"+r.id,r.complete===true&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob===p.git_blob);}
 ck("twelve-unique-whole-inputs",records.length===12&&Object.keys(byId).length===12);
 const old=get("original-source"),source=get("source"),audit=get("audit-copy"),delta=JSON.parse(get("delta")),api=JSON.parse(get("api")),binding=JSON.parse(get("binding")),scope=JSON.parse(get("scope")),status=JSON.parse(get("status")),prior=JSON.parse(get("historical-review"));
 const moduleName="P196.Actual196NongrowthAdjacency.TenFourSevenNineReturnFrontier",base="da31eb5af689e2f2bb5d7b8b3c8467bc386f7abe",auditOrigin="6e519f2c3c634e3111ff98ccb027ae71ae438934",current="7923134036653fd8d2de192f5d6a5fa9530d4eba";
 const oldDs=typeTools.declarations(old),newDs=typeTools.declarations(source),oldMap=Object.fromEntries(oldDs.map(d=>[d.name,d])),newMap=Object.fromEntries(newDs.map(d=>[d.name,d]));
 const oldTypes=typeTools.extract(old,get("original-audit"),moduleName),newTypes=typeTools.extract(source,audit,moduleName);
 ck("baseline-source-authority",byId["original-source"].ref===base&&delta.baseline.source_origin===base&&delta.baseline.git_blob===H(old).git_blob&&delta.baseline.bytes===H(old).bytes&&delta.baseline.sha256===H(old).sha256);
 ck("current-source-pin",eq(delta.current_source_pin,H(source)));
 ck("whole-original-audit-literal",audit===get("original-audit")&&byId["original-audit"].ref===auditOrigin);
 ck("exact-one-private-frame",delta.frame_count===1&&delta.frames.length===1&&delta.frames[0].declaration==="incoming_ten_four_seven_nine_growing_profile");
 const f=delta.frames[0];
 const exactOld="  have hl2 : carry p 2 = 1 := by\n    change (p 1+carry p 1)/10 = 1\n    rw [hp1,hl1]\n    omega\n";
 const exactNew="  have hl2 : carry p 2 = 1 := by\n    change (p 1+carry p 1)/10 = 1\n    rw [hp1,hl1]\n";
 ck("exact-old-fixed-frame",f.old===exactOld);
 ck("exact-new-fixed-frame",f.new===exactNew);
 ck("ten-byte-line-only",f.deleted_line==="    omega\n"&&f.deleted_bytes===10&&f.old===f.new+f.deleted_line&&H(f.deleted_line).bytes===10);
 ck("old-new-frame-pins",eq(H(f.old),f.old_frame_pin)&&eq(H(f.new),f.new_frame_pin));
 ck("unique-forward-frame",old.split(f.old).length===2);
 ck("unique-inverse-frame",source.split(f.new).length===2);
 ck("whole-forward-exact",old.replace(f.old,f.new)===source);
 ck("whole-inverse-exact",source.replace(f.new,f.old)===old);
 ck("exact-minus-ten-bytes",H(source).bytes===H(old).bytes-10&&delta.source_byte_delta===-10);
 ck("old-whole-private-declaration",oldMap[f.declaration].text===f.old_declaration&&eq(H(f.old_declaration),f.old_declaration_pin));
 ck("new-whole-private-declaration",newMap[f.declaration].text===f.new_declaration&&eq(H(f.new_declaration),f.new_declaration_pin));
 ck("private-declaration-forward-inverse",f.old_declaration.replace(f.old,f.new)===f.new_declaration&&f.new_declaration.replace(f.new,f.old)===f.old_declaration);
 ck("fixed-hypotheses-retained",f.new_declaration.includes("have hl1 : carry p 1 = 0 := by omega")&&f.new_declaration.includes("have hp1 := growing_ten_four_second_scalar (p 1) a hx1 hab hback1 he1")&&f.new_declaration.includes(exactNew));
 ck("all-thirty-six-declarations",oldDs.length===36&&newDs.length===36);
 let unrelated=0;
 for(let i=0;i<oldDs.length;i++){const a=oldDs[i],b=newDs[i];ck("literal-header:"+a.name,a.name===b.name&&a.text.split(":= by")[0]===b.text.split(":= by")[0]);if(a.name!==f.declaration){unrelated++;ck("literal-unrelated-declaration:"+a.name,a.text===b.text);}}
 ck("thirty-five-whole-unrelated-declarations",unrelated===35&&delta.unchanged_declarations.length===35&&delta.all_headers.length===36);
 const lines=(s,re)=>s.split("\n").filter(l=>re.test(l));
 ck("literal-imports",eq(lines(old,/^import /),lines(source,/^import /)));
 ck("literal-options",eq(lines(old,/^set_option /),lines(source,/^set_option /)));
 ck("literal-axiom-print-commands",eq(lines(old,/^#print axioms /),lines(source,/^#print axioms /)));
 ck("no-new-admission",!/\bsorry\b|\badmit\b|^\s*axiom\s/m.test(source));
 for(const key of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){
   ck("literal-original-interface:"+key,eq(oldTypes[key],newTypes[key]));
   ck("complete-current-api:"+key,eq(api[key],newTypes[key]));
   ck("complete-current-binding:"+key,eq(binding[key],newTypes[key]));
 }
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("historical-interface-only:"+key,eq(prior[key],oldTypes[key]));
 ck("three-explicit-imported-types",newTypes.endpoints.length===3&&api.explicit_imported_types===3&&binding.explicit_imported_types===3);
 const bytes=[1259,1682,4586],chars=[1201,1610,4396],callers=[11,9,9];
 newTypes.endpoints.forEach((name,i)=>{const short=name.split(".").pop();ck("literal-public-proof:"+short,oldMap[short].text===newMap[short].text);ck("raw-utf8-size:"+short,H(newTypes.raw_public_types[name]).bytes===bytes[i]&&api.raw_utf8_bytes[name]===bytes[i]);ck("separate-code-unit-size:"+short,newTypes.raw_public_types[name].length===chars[i]&&api.raw_utf16_code_units[name]===chars[i]);ck("exact-imported-callers:"+short,newTypes.explicit_argument_counts[name]===callers[i]&&newTypes.argument_order[name].length===callers[i]);ck("literal-expanded-audit:"+short,newTypes.raw_public_types[name]===newTypes.raw_expanded_types[name]);});
 const publicBody=newMap.actual196_one_five_ten_eleven_thirteen_incoming.text;
 ck("parameter-dependent-public-rewrite-retained",publicBody.includes("have hl2 : carry q 2 = a := by\n    change (q 1+carry q 1)/10 = a\n    rw [hp1,hl1]\n    omega"));
 ck("existing-binary-split-retained",newMap.two_eleven_growing_second_scalar.text===oldMap.two_eleven_growing_second_scalar.text&&newMap.two_eleven_growing_second_scalar.text.includes("rcases haCases with rfl | rfl"));
 ck("strict-current-source-origin",api.source_origin===current&&binding.source_origin===current&&binding.reviewed_commit===current);
 ck("strict-original-audit-origin",api.audit_origin===auditOrigin&&binding.audit_origin===auditOrigin);
 ck("current-source-path-pin",api.source.path==="research/checkpoints/actual196-ten-four-seven-nine-closed-goal-repair/sources/TenFourSevenNineReturnFrontier.lean.txt"&&eq(api.source,binding.source)&&api.source.git_blob===H(source).git_blob&&api.source.bytes===H(source).bytes&&api.source.sha256===H(source).sha256);
 ck("original-audit-path-pin",api.audit.path===byId["original-audit"].path&&eq(api.audit,binding.audit)&&api.audit.git_blob===H(audit).git_blob&&api.audit.bytes===H(audit).bytes&&api.audit.sha256===H(audit).sha256);
 ck("literal-current-audit-copy",api.audit_copy.git_blob===H(audit).git_blob&&binding.audit_copy.origin===current);
 ck("actual-seven-file-readback",binding.core_readbacks.length===7&&binding.core_readbacks.every(r=>r.ref===current&&r.whole_read===true)&&binding.actual_core_files.length===7&&binding.actual_core_files.every(r=>r.status==="added"));
 ck("historical-review-not-upgraded",scope.historical_genuine.ref===byId["historical-review"].ref&&scope.historical_genuine.current_review_credit===0&&scope.author_qualification.historical_review_not_upgraded===true);
 ck("prior-participation-disclosed",scope.author_qualification.prior_Task44_helper_authorship===true&&scope.author_qualification.prior_Task44_review_participation===true&&scope.author_qualification.Root_assigned_exact_scope===true&&scope.author_qualification.Native117_sibling_pattern_finding_attributed===true);
 ck("current-review-pending",scope.author_qualification.independent_current_review==="PENDING"&&binding.independent_current_review==="PENDING"&&status.independent_current_review==="PENDING");
 ck("current-status-uncompiled",status.source_commit===current&&status.status==="SOURCE_ONLY_UNCOMPILED"&&api.status==="SOURCE_ONLY_UNCOMPILED"&&binding.status==="SOURCE_ONLY_UNCOMPILED");
 ck("no-native-or-old-suite-claim",!status.native_acceptance&&!status.lean_executed&&!scope.native_acceptance&&!scope.lean_executed&&!scope.old_suites_replayed&&scope.scalar_diagnostics_executed===0);
 ck("zero-restricted-operations",["original_requests","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"].every(k=>status[k]===0));
 return {schema:"p196-targeted-author-source-checks-v1",status:checks.every(x=>x.ok)?"AUTHOR_SOURCE_API_CHECKS_PASS_NATIVE_PENDING":"FAIL",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,independent_review:false,native_acceptance:false,lean_executed:false,old_suites_replayed:false,scalar_diagnostics_replayed:false};
}
module.exports={run};
