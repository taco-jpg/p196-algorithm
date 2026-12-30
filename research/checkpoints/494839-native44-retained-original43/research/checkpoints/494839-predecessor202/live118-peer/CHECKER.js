function auditLive118Packet(docs,refs,api,H){
"use strict";
const checks=[],failures=[],j=JSON.stringify;
function ck(label,actual,expected){const pass=j(actual)===j(expected);const r={label,pass,actual,expected};checks.push(r);if(!pass)failures.push(r);}
function sq(s){return s.replace(/\s+/g," ").trim();}
function chkpin(label,text,p){ck(label,H.pin(text),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});}
const d=path=>{const x=docs.find(r=>r.path===path);if(!x)throw Error("missing "+path);return x;};
const finite=d("Finite.lean.txt"),actual=d("CurrentActual.lean.txt"),old=d("Actual.lean.txt");
const rec=JSON.parse(d("LOCAL_RECORDS.json").text),inverse=JSON.parse(d("SOURCE02_INVERSE.json").text);
const all=docs.concat(refs),byBlob=new Map(all.map(r=>[r.pin.git_blob,r]));
for(const r of all)chkpin("full text:"+r.path,r.text,r.pin);
ck("own/called/source/print counts",api.counts,{own:9,called:8,new_sources:2,prints:6});
ck("source02 whole forward",old.text.replace(inverse.before,inverse.after),actual.text);
ck("source02 whole reverse",actual.text.replace(inverse.after,inverse.before),old.text);
ck("one unique old changed region",old.text.split(inverse.before).length-1,1);
ck("one unique new changed region",actual.text.split(inverse.after).length-1,1);
ck("source-only correction",inverse.mathematical_statement_changed,false);
ck("source-only correction native calls",inverse.Lean_invocations,0);
for(const [kind,rs]of[["own",api.own],["called",api.called]])for(const r of rs){
 const file=byBlob.get(r.source.git_blob),tag=kind+":"+r.name;
 if(!file)throw Error("missing full API source "+r.name);
 chkpin(tag+":whole source",file.text,r.source);
 const start=file.text.indexOf(r.full);
 ck(tag+":source full declaration present",start>=0,true);
 ck(tag+":byte start",H.utf8(file.text.slice(0,start)).length,r.start_byte);
 ck(tag+":byte end",H.utf8(file.text.slice(0,start+r.full.length)).length,r.end_byte);
 ck(tag+":type separator body exact",r.type+r.separator+r.body,r.full);
 chkpin(tag+":full pin",r.full,r.full_pin);chkpin(tag+":type pin",r.type,r.type_pin);chkpin(tag+":body pin",r.body,r.body_pin);
 const m=api.source_map.find(x=>x.git_blob===r.source.git_blob);
 ck(tag+":physical source identity",[r.module,r.source_file],[m.module,m.path]);
 ck(tag+":qualified name",r.qualified_name,r.namespace+"."+r.name);
}

const heads=t=>[...t.matchAll(/^(?:private )?(def|theorem) (\w+)/gm)].map(m=>[m[1],m[2]]);
ck("finite all declarations",heads(finite.text),[["def","step"],["theorem","two_steps_force18"],["theorem","next_force8"],["theorem","eight_cannot_next1"],["theorem","no_four_step_profile"]]);
ck("actual all declarations",heads(actual.text),[["theorem","caps_row_shape"],["theorem","extend_five"],["theorem","caps_step"],["theorem","caps_profile54_58_excluded"]]);
ck("finite exact import",finite.text.match(/^import .+$/gm),["import P196.W20ScalarT240.LatePrefixTransport"]);
ck("actual exact import",actual.text.match(/^import .+$/gm),["import P196.W20ScalarT240.Terminal22Selected16Live118ObstructionFinite"]);
ck("four finite prints",finite.text.match(/^#print axioms .+$/gm),["#print axioms two_steps_force18","#print axioms next_force8","#print axioms eight_cannot_next1","#print axioms no_four_step_profile"]);
ck("two actual prints",actual.text.match(/^#print axioms .+$/gm),["#print axioms caps_step","#print axioms caps_profile54_58_excluded"]);
for(const q of[finite,actual])ck("no unsafe forms:"+q.path,/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(q.text),false);
ck("exact nested conjunction projections",actual.text.includes("exact ⟨he.1.1.1.1.1.1.2, he.1.1.1.1.2⟩"),true);
ck("definitional-goal command repaired",actual.text.includes("      rewrite [he]\n      rfl"),true);
ck("old closing command absent",actual.text.includes("      rw [he]\n      rfl"),false);
ck("List take/drop split",actual.text.includes("have hs := List.take_append_drop 5 q"),true);
ck("step equals full partial raw/drop",finite.text.includes("(partialRaw s q c.val).drop (advance s)"),true);
const stages=[[54,6,55,6],[55,6,56,6],[56,6,57,5],[57,5,58,5]];
for(const [s,k,t,n]of stages){
 ck("actual call:"+s,actual.text.includes("obtain ⟨c"+s+",_,e"+t+"⟩ := caps_step width rows hc b hb\n    "+s+" (by decide) (by decide) "+k+" (by decide) "+(s===57?"(by omega)":"hw")),true);
 ck("actual target identity:"+s,sq(actual.text).includes("change (rows.getD (b+"+t+") []).take "+n+"= step "+s+" ((rows.getD (b+"+s+") []).take "+k+") c"+s+" at e"+t),true);
}
ck("actual scalar phase retained",actual.text.includes("scalarCarry (b+s)"),true);
ck("relative scalar substitution absent",actual.text.includes("scalarCarry s"),false);
ck("width6 exact",actual.text.includes("(hw : 6≤width)"),true);
ck("no phase57 input assumption",/\(h57\s*:/.test(actual.text),false);
ck("no h27/h36/code/gate input",/\((?:h27|h36|hcode|code|hgate)\s*:/.test(actual.text),false);
ck("same four carries final composition",actual.text.includes("exact no_four_step_profile x c54 c55 c56 c57 p55 p56 p58"),true);

ck("all source bounded records",rec.records.length,76);
ck("saved scope",rec.scope,{two_step_cases:76,phase56_cases:2,phase57_cases:2,phase_start:54,phase_end:58,extra_coefficients:1});
const seen=new Set();
for(const r of rec.records){
 const key=[r.x,r.c54,r.c55].join("/");
 ck("record domain:"+key,Number.isInteger(r.x)&&0<=r.x&&r.x<19&&[0,1].includes(r.c54)&&[0,1].includes(r.c55),true);
 ck("record uniqueness:"+key,seen.has(key),false);seen.add(key);
 ck("same source literal:"+key,r.q54,[5,10,5,14,9,r.x]);
 ck("saved output lengths:"+key,[r.q55.length,r.q56.length],[6,6]);
 const premise=j(r.q55.slice(0,5))===j([7,6,6,10,4])&&j(r.q56.slice(0,5))===j([14,12,13,0,9]);
 const conclusion=j(r.q56)===j([14,12,13,0,9,18]);
 ck("stored premise flag:"+key,r.premise,premise);
 ck("stored conclusion flag:"+key,r.conclusion,conclusion);
 ck("stored implication:"+key,!premise||conclusion,true);
}
ck("76 distinct choices complete",seen.size,76);
ck("stored matched rows",rec.matches,rec.records.filter(r=>r.premise));
ck("only matching tuple",rec.matches.map(r=>[r.x,r.c54,r.c55]),[[9,0,0]]);
ck("phase56 two saved outputs",rec.at56,[{c:0,output:[8,7,4,10,8]},{c:1,output:[8,7,4,10,8]}]);
ck("phase57 both inlets",rec.at57.map(r=>r.c),[0,1]);
for(const r of rec.at57){
 ck("phase57 required target:"+r.c,r.target_prefix,[16,14,9,1]);
 ck("phase57 saved exclusion:"+r.c,j(r.output.slice(0,4))===j(r.target_prefix),false);
}
return{schema:"p196-live118-obstruction-independent-source-checks-v1",status:failures.length?"FAIL":"PASS",
 counts:{checks:checks.length,failed:failures.length,own:9,called:8,prints:6,saved_records:80},
 checks,failures,qualification:{source_only:true,compiled:false,predicate_replay:false,stored_records_checked_by_literal_equality_only:true}};
}
