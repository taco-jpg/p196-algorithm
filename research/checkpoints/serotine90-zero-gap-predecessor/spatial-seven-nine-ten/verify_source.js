"use strict";
function verifySpatial7910(input) {
  const U=Function(input.byte_utility.body+";return P196RawDataBytes;")(),checks=[];
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,pass)=>checks.push({name,pass:!!pass});
  const hash=(name,body,expected)=>{const a=id(body);for(const k of ["bytes","computed_git_blob","sha256"])check(name+" "+k,a[k]===expected[k]);};
  const files=new Map(input.files.map(f=>[f.path,f])),byKind=k=>input.files.find(f=>f.kind===k);
  const lean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const compact=s=>s.replace(/\s/g,"");
  hash("utility",input.byte_utility.body,input.byte_utility.identity);
  check("fixed utility",input.byte_utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const pins=["8365a45421f3f4a6541142c290f9c481a202d458","a950288f604f1985e57e0dfbf9a7ebf030f76125","56fa57825e49ad2aeb271f8f080a63ada4e7bb3c","4157fb49083453eff29c86eb2906f596550c432d","5fcf532bda3cb8550b3b68267535cc5e6bf1a774","b6d2479bfb695fb78a8949883836417ceb34a5c7","e1e91a41b4596d572fb5d2f995d8b42dadf809fc","36c930e800d52e5999ec2405b5ee9a1d6649d914","eab2762cad3e1d3bad87a759d4454be8294cc4e3"];
  check("nine complete unique files",files.size===9&&input.files.length===9);
  input.files.forEach((f,n)=>{hash("file "+n,f.body,f);check("selected file "+n,f.computed_git_blob===pins[n]);});
  hash("Foundation",input.foundation.body,input.foundation);
  check("fixed Foundation",input.foundation.computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  const api=JSON.parse(byKind("api").body),types=JSON.parse(byKind("types").body),closure=JSON.parse(byKind("closure").body);
  check("scope 2/2/9",eq(api.scope,{new_modules:2,full_endpoints:2,explicit_arguments:9,arities:[9,0]}));
  check("source-only NULL runtime",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native===null&&api.runtime===null&&api.base_commit===null);
  api.targets.forEach((t,n)=>{
    const src=files.get(t.source.path).body,aud=files.get(t.audit.path).body,code=lean(src);
    check("full source header "+n,src.includes(t.full_header+" := by"));
    check("full imported example "+n,aud.includes(t.full_header.replace(/^theorem\s+\S+/,"example")+" := by"));
    check("full type equality "+n,types.full_types[n].header===t.full_header&&types.full_types[n].result===t.full_result);
    const caller=n===0?["q","L","i","hq","hi","hNG","h0","h1","h2"]:[];
    check("full argument metadata "+n,eq(t.arguments,caller)&&t.arity===caller.length);
    const prefix=t.full_header.slice(0,t.full_header.lastIndexOf(") :")+1);
    if(n===0)check("exact caller binders",eq([...prefix.matchAll(/^\s*\(([^():]+)\s*:/gm)].flatMap(m=>m[1].trim().split(/\s+/)),["q","hq","hi","hNG","h0","h1","h2"])&&t.full_header.includes("(q : Nat → Nat) (L i : Nat)"));
    else check("ground example no caller",t.full_header.startsWith("theorem admissible_seven_nine_ten_outside_four_cases :"));
    check("only Foundation import "+n,eq([...code.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
    check("audit selected module "+n,aud.startsWith("import "+t.module+"\n"));
    check("no unjustified proof command "+n,!/\b(sorry|admit|axiom|native_decide)\b/.test(code));
    check("complete direct application "+n,compact(aud).includes(compact(n===0?"exact @"+t.public_name+" q L i hq hi hNG h0 h1 h2":"exact "+t.public_name)));
    check("source and audit axioms requests "+n,src.includes("#print axioms "+t.public_name.split(".").pop())&&aud.includes("#print axioms "+t.public_name));
  });
  check("three nodes two edges",closure.project_nodes===3&&closure.project_edges===2&&closure.nodes.length===3&&closure.edges.length===2);
  check("exact closure nodes",eq(closure.nodes.map(n=>n.source.computed_git_blob),[input.foundation.computed_git_blob,pins[0],pins[2]]));
  check("topological selected sources",eq(closure.new_source_build_order,api.targets.map(t=>t.module)));
  check("only Foundation edges",closure.edges.every(e=>e.to===input.foundation.module)&&eq(closure.edges.map(e=>e.from),api.targets.map(t=>t.module)));
  check("no fabricated Foundation object",closure.reuse_only[0].object===null);
  hash("inverse",input.inverse.body,input.inverse.identity);
  const inv=JSON.parse(input.inverse.body);
  check("nine full creations",inv.creations.length===9);
  inv.creations.forEach((p,n)=>{
    hash("before "+n,p.before,p.before_identity);hash("after "+n,p.after,p.after_identity);
    check("complete creation forward/inverse "+n,p.origin===""&&p.before===""&&files.get(p.path).body===p.after&&(p.before+p.after).slice(0,p.before.length)===p.before);
  });
  check("two full header transforms",inv.header_transforms.length===2);
  inv.header_transforms.forEach((h,n)=>{
    check("header forward "+n,h.source_header.replace(h.edit.before,h.edit.after)===h.audit_header);
    check("header inverse "+n,h.audit_header.replace(h.edit.after,h.edit.before)===h.source_header);
    check("header physical boundaries "+n,files.get(h.source_path).body.includes(h.source_header+h.source_boundary)&&files.get(h.audit_path).body.includes(h.audit_header+h.audit_boundary));
  });
  const copy=inv.literal_copies[0];hash("whole copy donor",copy.donor.body,copy.donor.identity);
  check("exact literal helper copy",inv.literal_copies.length===1&&copy.donor.identity.computed_git_blob==="6a15c7442fd763eda6f36d9e4be8391eb83ba2dc"&&copy.donor.body.slice(copy.donor.start,copy.donor.start+copy.characters)===copy.text&&files.get(copy.target.path).body.slice(copy.target.start,copy.target.start+copy.characters)===copy.text);
  check("copy not import",closure.copy_provenance_only[0].imported===false);
  const generic=files.get(api.targets[0].source.path).body;
  check("three balanced cells",(generic.match(/same_nongrowing_cell_balance q L/g)||[]).length===3);
  check("nine explicit normalized statements",(generic.match(/^  change /gm)||[]).length===9);
  check("six state proofs",(generic.match(/have hState :/g)||[]).length===6);
  check("both silent-nine splits",(generic.match(/by_cases hNine : q \(i\+1\) = 9/g)||[]).length===2);
  const actual=Function(byKind("diagnostic_source").body+";return spatial7910Diagnostic;")()(),saved=JSON.parse(byKind("diagnostic_result").body);
  check("exact local diagnostic reproduction",eq(actual,saved));
  const expected=[
    [[3,9,15],[0,0,0,1],[0,1,1,0]],[[3,14,14],[0,0,1,1],[0,1,1,1]],
    [[13,14,4],[0,1,1,0],[1,1,0,1]],[[3,4,15],[1,0,0,1],[0,0,1,0]],
    [[13,4,5],[1,1,0,0],[1,0,0,0]],[[13,9,4],[1,1,1,0],[1,0,0,1]]
  ];
  check("six exact necessary local rows",eq(actual.rows.map(r=>[r.coeff,r.low,r.high]),expected));
  actual.rows.forEach((r,n)=>{
    const clause="([q i,q (i+1),q (i+2)] = "+JSON.stringify(r.coeff)+" ∧ [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = "+JSON.stringify(r.low)+" ∧ [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] = "+JSON.stringify(r.high)+")";
    check("complete public profile "+n,compact(api.targets[0].full_result).includes(compact(clause)));
    for(let j=0;j<3;j++)check("three actual cell equations "+n+"/"+j,r.low[j+1]===Math.floor((r.coeff[j]+r.low[j])/10)&&r.high[j]===Math.floor((r.coeff[j]+r.high[j+1])/10)&&[7,9,10][j]+10*(r.low[j+1]+r.high[j])===2*r.coeff[j]+r.low[j]+r.high[j+1]);
  });
  const p=actual.physical,ex=files.get(api.targets[1].source.path).body;
  check("finite row admissible",Object.values(p.admissible).every(x=>x===true));
  check("finite room and nongrowth",p.room&&p.nongrowing);
  check("finite exact coefficients and carries",eq(p.q,[3,9,15,0,15,9,3])&&eq(p.carry,[0,0,0,1,0,1,1,0]));
  check("finite exact emissions",eq(p.output,[7,9,10,2,10,9,7]));
  check("finite outside false four-case proposal",p.outside_original_four);
  check("decimal realization",eq(p.decimal_column_sums,p.q)&&BigInt(p.decimal_number)+BigInt(p.decimal_reverse)===BigInt(p.decimal_next));
  check("Lean exact finite definition",ex.includes(api.definitions[0].full_definition));
  check("Lean two finite enumerations",(ex.match(/j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6/g)||[]).length===2);
  check("Lean even center and ordinary decide",ex.includes("have hIndex : j = 3 := by omega")&&ex.includes("all_goals decide"));
  hash("correction",input.correction.body,input.correction.identity);const correction=JSON.parse(input.correction.body);
  check("false proposal retained",correction.status==="FOUR_CASE_PROPOSAL_REFUTED_BY_EXACT_FINITE_ADMISSIBLE_ROW");
  check("corrected rows and fixture",eq(correction.true_necessary_local_rows,actual.rows)&&eq(correction.physical_counterexample.q,p.q));
  check("no caller restriction",inv.mathematical_reuse.caller_restriction_added===false);
  check("no native/provider/ref operations",eq(actual.operations,{provider:0,native:0,refs:0}));
  return {schema:"p196-spatial-seven-nine-ten-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,scope:api.scope,checks,qualification:"Source/data/inverse checks only. No Lean elaboration or native acceptance is asserted."};
}
