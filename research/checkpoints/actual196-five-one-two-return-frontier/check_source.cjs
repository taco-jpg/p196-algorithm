"use strict";
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}

function declarationBody(s,n){
 const ds=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];const i=ds.findIndex(d=>d[1]===n);if(i<0)throw Error(n);
 let end=i+1<ds.length?ds[i+1].index:s.length;let b=s.slice(ds[i].index,end);
 b=b.split(/^#print axioms/m)[0].split(/^end /m)[0];
 b=b.replace(/\n\/--[\s\S]*?-\/\s*$/,"");return b.trimEnd();
}

function run(inputs,api,H){
 const checks=[];function C(name,ok,details){checks.push({name,ok:!!ok,...(details===undefined?{}:{details})});}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const refs=inputs.references;
 C("eleven complete ordinary source references",Array.isArray(refs)&&refs.length===11);
 for(const r of refs)C("whole immutable body "+r.name,r.complete===true&&eq(H(r.content),r.hash)&&/^[0-9a-f]{40}$/.test(r.ref));
 function R(commit,suffix){const r=refs.find(x=>x.ref===commit&&x.path.endsWith(suffix));if(!r)throw Error("Missing ordinary source "+commit+" "+suffix);return r;}
 const core="650ef70f5c209656498eecf74e568bf9777e45ee";
 const source=R(core,"/sources/FiveOneTwoReturnFrontier.lean.txt"),audit=R(core,"/sources/ImportedAudit.lean.txt");
 const recovery=JSON.parse(R(core,"/RECOVERY.json").content),status=JSON.parse(R(core,"/SOURCE_STATUS.json").content);
 const s=source.content,a=audit.content;
 C("whole current source origin and path",api.source_origin===core&&api.source.commit===core&&api.source.path===source.path);
 C("whole current audit origin and path",api.audit_origin===core&&api.audit.commit===core&&api.audit.path===audit.path);
 for(const [name,r,p] of [["source",source,api.source],["audit",audit,api.audit]])
   C("complete current "+name+" bytes/SHA/Git",["bytes","sha256","git_blob"].every(k=>p[k]===r.hash[k]));
 C("source-only author status",api.status==="SOURCE_ONLY_UNCOMPILED"&&status.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false&&status.native_acceptance===false);
 C("independent review not claimed",api.independent_review==="PENDING"&&status.independent_review==="PENDING");
 C("P196 unresolved and no occurrence claim",status.p196==="UNDECIDED"&&status.original_predecessor_occurrence_asserted===false);
 const imports=[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
 C("Foundation and Prefix only",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"])&&eq(imports,api.lean_imports));
 C("no unaccepted Lean import",eq(api.new_unaccepted_lean_imports,[])&&eq(status.new_unaccepted_lean_imports,[]));
 C("explicit namespace and autoImplicit false",s.includes("namespace "+api.namespace+"\n")&&s.includes("set_option autoImplicit false"));
 C("no placeholders or added axioms",!/\b(?:sorry|admit|native_decide)\b/.test(s+"\n"+a)&&!/^\s*(?:axiom|constant|opaque)\s/m.test(s+"\n"+a));
 C("known Std tactic compatibility",!/\b(?:by_contra|norm_num)\b/.test(s));
 const x=extractNative119(s,a,api.namespace);
 C("four public endpoints and imported examples",x.public_names.length===4&&x.example_count===4&&api.explicit_imported_types===4&&eq(x.public_names,api.endpoints));
 C("twenty-seven private declarations",x.private_names.length===27);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])
   C("complete reconstructed "+key,eq(x[key],api[key]));
 const rawExpected=[1030,1006,1189,2750],fullExpected=[1024,1000,1183,2744];
 const argOrder=["k","W","e","d","hcanon","hW","he","h0","h1","h2","h3"];
 for(let i=0;i<x.public_names.length;i++){
   const n=x.public_names[i];
   C("literal source/audit type "+n,x.raw_public_types[n]===x.raw_expanded_types[n]&&x.full_public_types[n]===x.full_expanded_types[n]);
   C("all eleven imported callers "+n,eq(x.argument_order[n],argOrder)&&x.calls[n].endpoint===n&&eq(x.calls[n].args,argOrder)&&x.explicit_argument_counts[n]===11);
   C("exact raw/trimmed UTF8 size "+n,H(x.raw_public_types[n]).bytes===rawExpected[i]&&H(x.full_public_types[n]).bytes===fullExpected[i]&&api.raw_type_bytes[n]===rawExpected[i]&&api.full_type_bytes[n]===fullExpected[i]);
   C("actual canonical orbit hypothesis "+n,x.full_public_types[n].includes("(hcanon : Canonical (orbit 196 k) d W)")&&x.full_public_types[n].includes("(he : e ≤ 1)"));
   C("explicit source axiom print "+n,s.includes("#print axioms "+n.split(".").at(-1)));
 }
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])
   C("source checkpoint retains "+key,eq(recovery[key],api[key]));
 C("sixteen literal credited declarations",api.literal_copied_declarations.length===16);
 for(const d of api.literal_copied_declarations){
   const r=R(d.commit,d.path),b=declarationBody(s,d.name),db=declarationBody(r.content,d.name);
   C("literal copied declaration "+d.name,b===db&&d.literal===true&&eq(H(db),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob})&&eq(r.hash,d.donor_source));
 }
 const oldSource=R("f83ebc14496eea1c1707bfff0562a6302109340b","/checkpoint/FiveOneTwoReturnFrontier.partial.lean.txt").content;
 const oldAudit=R("f83ebc14496eea1c1707bfff0562a6302109340b","/checkpoint/ImportedAudit.partial.lean.txt").content;
 const ox=extractNative119(oldSource,oldAudit,api.namespace),oldNames=[...oldSource.matchAll(/^(?:private )?(?:def|theorem|abbrev) ([A-Za-z_][A-Za-z0-9_]*)/gm)].map(m=>m[1]);
 C("initial checkpoint has twenty-one complete declarations",oldNames.length===21);
 for(const name of oldNames)C("initial whole declaration preserved "+name,declarationBody(oldSource,name)===declarationBody(s,name));
 C("initial public type and exact audit retained",ox.raw_public_types[x.public_names[0]]===x.raw_public_types[x.public_names[0]]&&ox.raw_expanded_types[x.public_names[0]]===x.raw_expanded_types[x.public_names[0]]);
 const adapted=api.adapted_argument,root=R(adapted.commit,adapted.path).content;
 C("existing five-one argument credited as adaptation",adapted.private_declaration==="incoming_five_one_eighteen_four_plus_five_profile"&&root.includes("private theorem "+adapted.private_declaration)&&/adapted argument/.test(adapted.scope));

 function body(name){return declarationBody(s,name);}
 const five=body("five_one_forces_nongrowing");
 C("five-one obstruction keeps both width branches",five.includes("by_cases hng : carry p L = 0")&&five.includes("growing_head_small _ _ _ 5")&&five.includes("change p 0 = 14 at hp0"));
 C("five-one scalar proof explicitly splits high bit",five.includes("a = 0 ∨ a = 1")&&five.includes("rw [ha0] at he1")&&five.includes("rw [ha1] at he1"));
 const first=body("nongrowing_five_one_two_nine_plus_five_profile");
 C("first complete nongrowing scalar profile",first.includes("p 0 = 2 ∧ p 1 = 10 ∧ p 2 = 10 ∧ p 3 = 14+2*e"));
 C("first complete carry vectors",first.includes("[0,0,1,1,1]")&&first.includes("[0,1,1,1,e]"));
 C("first width-eight guard uses actual overlapping carry",first.includes("L = 8 → e = 1")&&first.includes("carry p 4 = e")&&first.includes("exact hc4.symm.trans hl4"));
 C("first fourth splits and retains both e values",body("ng_one_one_nine_plus_five").includes("e = 0 ∨ e = 1")&&body("ng_one_one_nine_plus_five").includes("ng_one_one_nine")&&body("ng_one_one_nine_plus_five").includes("ng_one_one_fourteen"));
 const firstPub=body("actual196_five_one_two_nine_plus_five_incoming");
 C("first lift selects actual predecessor at same clock",firstPub.includes("actual_predecessor k W d hk hcanon hW")&&firstPub.includes("Canonical (orbit 196 (k-1)) p W"));
 C("first lift preserves whole join",firstPub.includes("∀ i : Nat, i < W")&&firstPub.includes("ha,hng,hnext,hjoin"));
 const second=body("two_ten_ten_large_fourth_forces_nongrowing");
 C("second growing alternative checked explicitly",second.includes("by_cases hng : carry p L = 0")&&second.includes("change p 0 = 11 at hp0")&&second.includes("growing_two_ten_ten_third_scalar"));
 C("second growing fourth upper bound is twelve",second.includes("Nat.mod_lt (p 3+b)")&&second.includes("(2+9*b+c)%10 ≤ 3")&&second.includes("nextColumns p L 3 = 14+2*e"));
 C("second scalar proofs retain high-bit cases",body("growing_two_ten_second_scalar").includes("a = 0 ∨ a = 1")&&body("growing_two_ten_ten_third_scalar").includes("b = 0 ∨ b = 1"));
 const secondNg=body("nongrowing_two_ten_ten_fourteen_plus_two_profile");
 C("second nongrowing profile and all-zero ports",secondNg.includes("p 0 = 1 ∧ p 1 = 5 ∧ p 2 = 5 ∧ p 3 = 7+e")&&(secondNg.match(/\[0,0,0,0,0\]/g)||[]).length>=2);
 const secondPub=body("actual196_two_ten_ten_fourteen_plus_two_incoming");
 C("second lift keeps same width and full join",secondPub.includes("Canonical (orbit 196 (k-1)) p W")&&secondPub.includes("ha,hng,hnext,hjoin"));
 for(const n of ["growing_one_five_five_third_scalar","growing_one_five_five_seven_plus_fourth_scalar"])
   C("bounded binary proof split "+n,(body(n).match(/= 0 ∨ .* = 1/g)||[]).length===2&&body(n).includes("all_goals omega"));
 const terminal=body("growing_one_five_five_seven_plus_profile");
 C("terminal four scalar columns retained",terminal.includes("p 0 = 10 ∧ p 1 = 4+9*a ∧ p 2 = 1+9*b ∧ p 3 = 6+e+9*c"));
 C("terminal four bounded reflected bits retained",terminal.includes("∃ a b c t : Nat, a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1"));
 C("terminal complete low/high ports",terminal.includes("[0,1,a,b,c]")&&terminal.includes("[1,a,b,c,t]"));
 for(const L of [4,5,6])C("actual width-"+L+" symmetry obstruction preserved",terminal.includes("have hnot"+L+" : L ≠ "+L)&&terminal.includes("intro h"+L)&&terminal.includes("ha.2.2.2.1 "+(L-4)));
 C("terminal width-seven central parity and overlap",terminal.includes("L = 7 → c = e ∧ t = b")&&terminal.includes("ha.2.2.2.2 3")&&terminal.includes("hc3.symm.trans hl3"));
 C("terminal width-eight identical carry equality",terminal.includes("L = 8 → c = t")&&terminal.includes("exact hl4.symm.trans hc4"));
 const terminalPub=body("actual196_one_five_five_seven_plus_incoming");
 C("terminal NG alternative eliminated by accepted prefix theorem",terminalPub.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two")&&terminalPub.includes("by_cases hng : carry (columnSum p L) L = 0"));
 C("terminal same predecessor has growing width equation",terminalPub.includes("L+1 = W")&&terminalPub.includes("hcanP,ha,hLW")&&terminalPub.includes("hg,hnext,hjoin"));
 const comp=body("actual196_five_one_two_three_step_return_frontier"),type=x.full_public_types[x.public_names[3]];
 C("composition calls all three standalone APIs",x.public_names.slice(0,3).every(n=>comp.includes(n.split(".").at(-1))));
 for(const [v,clock,width] of [["p","(k-1)","W"],["q","((k-1)-1)","W"],["r","(((k-1)-1)-1)","L"]])
   C("composition retains actual "+v+" map and clock",type.includes("Canonical (orbit 196 "+clock+") "+v+" "+width));
 C("composition retains all three strict clock decreases",type.includes("(k-1) < k")&&type.includes("((k-1)-1) < (k-1)")&&type.includes("(((k-1)-1)-1) < ((k-1)-1)"));
 C("composition retains original e and both width guards",type.includes("(W = 8 → e = 1)")&&type.includes("(L = 7 → c = e ∧ t = b)")&&type.includes("(L = 8 → c = t)"));
 C("composition retains all three whole joins",(type.match(/∀ i : Nat, i < W/g)||[]).length===3);
 C("composition retains three complete low and high histories",(type.match(/\[carry \(columnSum/g)||[]).length===6);
 C("composition threads same witnesses without reselection",comp.includes("(k-1) W e p hcanP hW he hp0 hp1 hp2 hp3")&&comp.includes("((k-1)-1) W e q hcanQ hW he hq0 hq1 hq2 hq3"));
 C("composition returns all original row/join/carry payloads",comp.includes("hngP,hngQ,hgR,hnextP,hnextQ,hnextR,hjoinP,hjoinQ,hjoinR")&&comp.includes("hrowP,hloP,hhiP,hrowQ,hloQ,hhiQ,hrowR,hloR,hhiR"));
 C("new terminal remains a family rather than false claim",!type.endsWith("False")&&type.includes("[10,4+9*a,1+9*b,6+e+9*c]"));
 const upstream=R("b244a9fdcc74ff86666f53f071fed8b882aa22d4","/sources/TenTwoFiveNineIncoming.lean.txt").content;
 C("upstream first-G alternative is preserved as separate input",upstream.includes("[9,12,2+9*a,7+9*b]")&&!imports.some(n=>n.endsWith("TenTwoFiveNineIncoming")));
 C("new endpoint is restricted to existing nongrowing port",x.full_public_types[x.public_names[3]].includes("(h0 : columnSum d W 0 = 5)")&&x.full_public_types[x.public_names[3]].includes("(h1 : columnSum d W 1 = 1)"));
 const failed=checks.filter(c=>!c.ok);
 return {schema:"p196-author-source-api-checks-v1",status:failed.length?"FAIL":"PASS",passed:checks.length-failed.length,failed:failed.length,checks,source_only:true,native_execution:false,independent_review:false,arithmetic_census_executed:false,old_suite_replayed:false,explicit_imported_types:4,complete_input_count:refs.length,complete_input_bytes:refs.reduce((n,r)=>n+r.hash.bytes,0),source:source.hash,audit:audit.hash};
}
module.exports={run,extractNative119,declarationBody};
