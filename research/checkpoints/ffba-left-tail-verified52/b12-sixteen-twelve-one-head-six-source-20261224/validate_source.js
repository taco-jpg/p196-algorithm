function validateHeadSix(P,H){
const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),s=P["RootEightThirteenTwelveSixteenTwelveOneHeadSix.lean"],p=P["support/RootEightThirteenTwelveSixteenTwelveOneThird.lean"],d=JSON.parse(P["dependency_bindings.json"]),h=JSON.parse(P["complete_headers.json"]),i=H.inspectLeanSource(s),j=H.inspectLeanSource(p);
ck("current29910B/source",H.sha256(s)==="d209bfd12d727069cb5efb900fda5fca5250ebac17b2bae013dbfd24bcb732f5"&&H.utf8(s).length===29910);
ck("parent22e4",H.sha256(p)==="22e4e5d90bbb7bb2b8397eb46f99db9251ae634eb1d7601d8aa35e4a3f8fffa3");
ck("one import/six headers/three audits",i.imports.length===1&&i.imports[0]===d.direct_imports[0].module&&Object.keys(i.declarations).length===6&&i.audits.length===3);
ck("exact complete headers",JSON.stringify(i.declarations)===JSON.stringify(h.source_headers));
const old=j.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one_third"].header,cur=i.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one_head_six"].header;
ck("literal entire77 header",cur.startsWith(old.replace("returning_phase10_twelve_one_sixteen_twelve_one_third","returning_phase10_twelve_one_sixteen_twelve_one_head_six").replace(/ :=$/,"")));
ck("literal77 constructor",s.match(/  exact ⟨hold,h8,h9,[^\n]+⟩/)[0]===p.match(/  exact ⟨hold,h8,h9,[^\n]+⟩/)[0].replace(/⟩$/,",hhead6⟩"));
ck("77 to78 names",h.parent_constructor_names.length===77&&h.current_constructor_names.length===78&&JSON.stringify(h.current_constructor_names.slice(0,-1))===JSON.stringify(h.parent_constructor_names));
ck("no admissions",!/\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b|\bby_contra\b|\brun_tac\b/.test(s));
const core=JSON.parse(P["evidence/accepted514_core.json"]),cm=new Map(core.pairs.map(x=>[x.module,x]));
ck("exact514 authority",core.pairs.length===514&&H.sha256(P["evidence/accepted514_core.json"])==="236f495760932041cca56ded7dfa1f475aa963470c937578cbaa5646d8ef485a");
ck("24 support/17 accepted",d.source_snapshots.length===24&&d.exact_accepted_api_tuples.length===17);
for(const r of d.source_snapshots){const t=P[r.path],x=H.inspectLeanSource(t);ck("source "+r.path,H.sha256(t)===r.source_sha256&&H.utf8(t).length===r.utf8_bytes);ck("headers "+r.path,JSON.stringify(x.declarations)===JSON.stringify(h.source_api_headers[r.path]));if(r.accepted_tuple)ck("accepted "+r.module,JSON.stringify(cm.get(r.module))===JSON.stringify(r.accepted_tuple)&&r.source_sha256===r.accepted_tuple.source_sha256&&JSON.stringify(x.imports)===JSON.stringify(r.accepted_tuple.imports));}
const a=d.inherited_private_terms[0];ck("private macro target",P[a.macro_source].includes(String.fromCharCode(96)+a.target_declaration)&&H.inspectLeanSource(P[a.target_source]).declarations[a.target_declaration].header===a.complete_header);
for(const t of ["(digits K 0++[4+exitCarry K 0])","(digits H 1++[2+exitCarry H 1])","(digits K ((w+1)/10)++[8+exitCarry K ((w+1)/10)])","have hed0 : e/10=0 := Nat.div_eq_of_lt (by omega)","((Q 23).headD 0=7 → b=3 ∧ c=0)","Q V B hold hB10 (hthird23 hF16 hd12 hone) h17zero h19one hstates23"])ck("contract "+t,s.includes(t));
return {schema:"p196-twelve-one-head-six-author-validation/v1",status:C.every(x=>x.pass)?"PASS_SOURCE_TEXT_API_AND_TRANSPORT":"FAIL",passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),checks:C,execution:{V8_text_hash_API_only:true,lean:0,checker:0,replay:0,intake:0,object:0,archive:0,ref:0}};
}
