"use strict";
const typeTools = (() => { const module = {exports:{}};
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

return module.exports; })();
function run(records,H) {
  const checks=[];
  const ck=(id,ok)=>checks.push({id,ok:!!ok});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const byId=Object.fromEntries(records.map(r=>[r.id,r]));
  const get=id=>{if(!byId[id])throw Error("Missing input "+id);return byId[id].content;};
  for(const r of records){const p=H(r.content);ck("input-pin:"+r.id,r.complete===true&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob===p.git_blob);}
  ck("unique-complete-inputs",records.length===13&&Object.keys(byId).length===13);
  const old=get("original-source"),source=get("source"),audit=get("audit-copy");
  const delta=JSON.parse(get("delta")),api=JSON.parse(get("api")),scope=JSON.parse(get("scope")),status=JSON.parse(get("status")),binding=JSON.parse(get("binding")),prior=JSON.parse(get("historical-review"));
  const moduleName="P196.Actual196NongrowthAdjacency.TenFourEightOneReturnFrontier";
  const original="8d3df72fdff1064fc0fe4ba12b3bf261945bf7bd";
  const current="084f722dcab6565580a371756414a98c01edbf56";
  const oldDs=typeTools.declarations(old),newDs=typeTools.declarations(source);
  const oldMap=Object.fromEntries(oldDs.map(d=>[d.name,d])),newMap=Object.fromEntries(newDs.map(d=>[d.name,d]));
  const oldTypes=typeTools.extract(old,get("original-audit"),moduleName),newTypes=typeTools.extract(source,audit,moduleName);
  ck("original-source-authority",byId["original-source"].ref===original&&delta.baseline.source_origin===original&&delta.baseline.git_blob===H(old).git_blob&&delta.baseline.sha256===H(old).sha256&&delta.baseline.bytes===H(old).bytes);
  ck("current-source-pin",eq(H(source),delta.current_source_pin));
  ck("whole-original-audit-literal",audit===get("original-audit")&&byId["original-audit"].ref===original);
  ck("exact-five-frames",delta.frame_count===5&&delta.frames.length===5&&new Set(delta.frames.map(f=>f.declaration)).size===5);
  ck("exact-byte-delta",H(source).bytes-H(old).bytes===461&&delta.source_byte_delta===461);
  const expectedWrappers={five_two_forces_nongrowing:"carry p L = 0",two_eleven_small_third_forces_nongrowing:"carry p L = 0",ten_four_eight_one_forces_nongrowing:"carry p L = 0",one_five_ten_fourteen_source_width_seven:"7 ≤ L"};
  let forward=old,inverse=source;
  for(const f of delta.frames){
    ck("old-whole-declaration:"+f.declaration,oldMap[f.declaration]?.text===f.old&&eq(H(f.old),f.old_pin));
    ck("new-whole-declaration:"+f.declaration,newMap[f.declaration]?.text===f.new&&eq(H(f.new),f.new_pin));
    ck("unique-forward-frame:"+f.declaration,forward.split(f.old).length===2);
    forward=forward.replace(f.old,f.new);
    if(f.kind==="decidable-case-wrapper"){
      const marker="  by_contra hn\n",parts=f.old.split(marker);
      const expected=parts[0]+"  by_cases hn : "+expectedWrappers[f.declaration]+"\n  · exact hn\n  · apply False.elim\n"+parts[1].split("\n").map(line=>"  "+line).join("\n");
      ck("exact-decidable-wrapper:"+f.declaration,parts.length===2&&f.proposition===expectedWrappers[f.declaration]&&f.new===expected);
      const negative=f.new.split("  · apply False.elim\n")[1];
      ck("unchanged-contradiction-body:"+f.declaration,negative.split("\n").map(line=>line.slice(2)).join("\n")===parts[1]);
    }else{
      const donor=typeTools.declarations(get("scalar-donor")).find(d=>d.name==="two_eleven_growing_second_scalar");
      ck("literal-existing-scalar",f.declaration==="two_eleven_growing_second_scalar"&&f.kind==="literal-existing-binary-split"&&donor.text===f.new);
      ck("same-free-scalar-header",f.old.split(":= by")[0]===f.new.split(":= by")[0]);
      ck("existing-binary-cases",f.new.includes("have haCases : a = 0 ∨ a = 1 := by omega\n  rcases haCases with rfl | rfl\n  all_goals constructor <;> omega")&&H(f.new).bytes-H(f.old).bytes===87);
      ck("scalar-donor-authority",f.donor_origin===byId["scalar-donor"].ref&&f.donor_path===byId["scalar-donor"].path&&scope.scalar_reuse.declaration_pin.git_blob===H(f.new).git_blob);
    }
  }
  for(const f of [...delta.frames].reverse()){ck("unique-inverse-frame:"+f.declaration,inverse.split(f.new).length===2);inverse=inverse.replace(f.new,f.old);}
  ck("whole-forward-exact",forward===source);
  ck("whole-inverse-exact",inverse===old);
  ck("all-thirty-two-declarations",oldDs.length===32&&newDs.length===32);
  const changed=new Set(delta.frames.map(f=>f.declaration));
  let unchangedCount=0;
  for(let i=0;i<oldDs.length;i++){
    const a=oldDs[i],b=newDs[i];
    ck("literal-header:"+a.name,a.name===b.name&&a.text.split(":= by")[0]===b.text.split(":= by")[0]);
    if(!changed.has(a.name)){unchangedCount++;ck("literal-unrelated-declaration:"+a.name,a.text===b.text);}
  }
  ck("twenty-seven-unrelated-declarations",unchangedCount===27&&delta.unchanged_declarations.length===27);
  const lines=(s,re)=>s.split("\n").filter(l=>re.test(l));
  ck("imports-literal",eq(lines(old,/^import /),lines(source,/^import /))&&lines(source,/^import /).length===2);
  ck("options-literal",eq(lines(old,/^set_option /),lines(source,/^set_option /)));
  ck("axiom-print-commands-literal",eq(lines(old,/^#print axioms /),lines(source,/^#print axioms /)));
  ck("all-four-targeted-contradictions-removed",(old.match(/\bby_contra\b/g)||[]).length===4&&!/\bby_contra\b/.test(source));
  ck("no-admission-or-unavailable-norm-num",!/\bsorry\b|\badmit\b|^\s*axiom\s|\bnorm_num\b/m.test(source));
  for(const key of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){
    ck("literal-original-interface:"+key,eq(newTypes[key],oldTypes[key]));
    ck("complete-current-api:"+key,eq(api[key],newTypes[key]));
    ck("complete-current-binding:"+key,eq(binding[key],newTypes[key]));
  }
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("historical-interface-only:"+key,eq(prior[key],oldTypes[key]));
  ck("exact-two-public-endpoints",newTypes.endpoints.length===2&&api.explicit_imported_types===2&&binding.explicit_imported_types===2);
  const sizes=[1226,3389];
  newTypes.endpoints.forEach((name,i)=>{
    const short=name.split(".").pop();
    ck("literal-public-proof:"+short,oldMap[short].text===newMap[short].text);
    ck("raw-public-size:"+short,H(newTypes.raw_public_types[name]).bytes===sizes[i]);
    ck("complete-nine-callers:"+short,newTypes.explicit_argument_counts[name]===9&&eq(newTypes.argument_order[name],["k","W","d","hcanon","hW","h0","h1","h2","h3"]));
    ck("literal-expanded-audit:"+short,newTypes.raw_public_types[name]===newTypes.raw_expanded_types[name]);
  });
  ck("strict-source-origin",api.source_origin===current&&binding.source_origin===current&&binding.reviewed_commit===current);
  ck("strict-original-audit-origin",api.audit_origin===original&&binding.audit_origin===original);
  ck("source-path-and-pin",api.source.path==="research/checkpoints/actual196-ten-four-eight-one-compatibility-repair/sources/TenFourEightOneReturnFrontier.lean.txt"&&eq(api.source,binding.source)&&api.source.git_blob===H(source).git_blob&&api.source.sha256===H(source).sha256&&api.source.bytes===H(source).bytes);
  ck("original-audit-path-and-pin",api.audit.path===byId["original-audit"].path&&eq(api.audit,binding.audit)&&api.audit.git_blob===H(audit).git_blob&&api.audit.sha256===H(audit).sha256&&api.audit.bytes===H(audit).bytes);
  ck("literal-audit-copy-pin",api.audit_copy.git_blob===H(audit).git_blob&&binding.audit_copy.origin===current);
  ck("seven-actual-core-readbacks",binding.core_readbacks.length===7&&binding.core_readbacks.every(r=>r.ref===current&&r.whole_read===true)&&binding.actual_core_files.length===7&&binding.actual_core_files.every(f=>f.status==="added"));
  ck("current-status-still-uncompiled",status.source_commit===current&&status.status==="SOURCE_ONLY_UNCOMPILED"&&api.status==="SOURCE_ONLY_UNCOMPILED"&&binding.status==="SOURCE_ONLY_UNCOMPILED");
  ck("historical-review-not-upgraded",scope.historical_genuine.ref===byId["historical-review"].ref&&scope.historical_genuine.current_review_credit===0&&scope.qualification.independent_current_review==="PENDING");
  ck("prior-authorship-disclosed",scope.qualification.historical_Task37_source_authorship===true&&scope.qualification.root_assigned_repair_scope===true&&scope.qualification.existing_scalar_reused===true);
  ck("separate-task44-blocker-untouched",scope.non_scope.task44_fixed_numeric_post_rw_frame==="Untouched; separate known supplier obligation"&&!/^import .*TenFourSevenNine/m.test(source));
  ck("no-native-or-old-suite-claim",!status.native_acceptance&&!status.lean_executed&&!scope.qualification.old_suites_replayed&&scope.qualification.scalar_diagnostics_executed===0);
  ck("no-restricted-operations",["original_requests","parser_invocations","archive_requests","opaque_body_reads","ref_mutations","workflow_mutations"].every(k=>status[k]===0));
  return {schema:"p196-targeted-author-source-checks-v1",status:checks.every(c=>c.ok)?"AUTHOR_SOURCE_API_CHECKS_PASS_NATIVE_PENDING":"FAIL",passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,whole_original_interface_preserved:true,independent_review:false,native_acceptance:false,lean_executed:false,scalar_diagnostics_replayed:false,old_suites_replayed:false};
}
module.exports={run};
