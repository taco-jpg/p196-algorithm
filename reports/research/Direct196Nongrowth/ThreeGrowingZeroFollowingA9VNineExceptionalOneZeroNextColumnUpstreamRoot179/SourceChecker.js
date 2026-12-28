function checkT17UpstreamSource(I,U) {
 const checks=[],identities=[],seen=new Set(),errors=[];
 const req=(label,pass,detail=null)=>checks.push({label,pass:!!pass,detail:pass?null:detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const recEq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 for(const [sha,x] of Object.entries(I.pool)){
  const got=U.rawIdentity(U.utf8Encode(x.body));
  if(!recEq(got,x.record)||sha!==got.computed_git_blob)errors.push({sha,got,record:x.record});
  if(!seen.has(sha)){seen.add(sha);identities.push({sha,record:got});}
 }
 const body=role=>I.pool[I.refs[role]].body,record=role=>I.pool[I.refs[role]].record;
 const read=Function(body("parser")+";return declaration;")(),terms=Function(body("tokenizer")+";return terms;")();
 const s=body("source"),a=body("audit"),p=body("parent_source"),prior=body("prior_source"),M=JSON.parse(body("map")),V=JSON.parse(body("inverse"));
 const c=read(s,I.endpoint),d=read(p,I.parent_endpoint);
 req("whole-body authentication",errors.length===0,errors);
 req("all explicit source roles resolved",Object.values(I.refs).every(sha=>I.pool[sha]));
 req("selected first complete source unchanged",I.refs.source==="81421f98d01558b1a2625d96f843edd804b2bbf1");
 req("selected first complete audit unchanged",I.refs.audit==="9b410676034e2afebe82aef484a59b1c3064beee");
 req("literal parent pair",I.refs.parent_source==="e8b52ed7d961c5b0c52a992a20ac652c5b4279ca"&&I.refs.parent_audit==="15e55f4c7cdd7b047f496fb78eda14b818ee722c");
 req("literal prior and inspected donor",I.refs.prior_source==="879d8760fb39d75a8f978d8520a34350d7484b0f"&&I.refs.helper_inspection==="0a278ac478bbf41b17513e0f34e4d8a9f0d0d9d0");
 req("whole Foundation supplied",I.refs.foundation==="8a865176625283648a8a20dd2411ed77670eb0a2");
 req("same original63 named header",c.header===d.header&&same(c.args,d.args)&&c.args.length===63);
 const refinement="((d (i+7)=14 ∨ d (i+7)=16 ∨ d (i+7)=17) →\n      e (i+6)=7 ∧ a (i+6)=10) ∧\n    (d (i+7)=14 → e (i+7)=7 ∧ (a (i+7)=6 ∨ a (i+7)=15)) ∧\n    ((d (i+7)=16 ∨ d (i+7)=17) → e (i+7)=9 ∧ a (i+7)=8)";
 req("whole parent plus exact three conditional refinements",c.result==="("+d.result+") ∧\n    "+refinement);
 req("operand map complete type",M.original_named_header===d.header&&M.whole_parent_result===d.result&&M.refinement===refinement&&M.complete_result===c.result);
 const fq=I.parent_module+"."+I.parent_endpoint;
 const callStart=c.proof.indexOf(fq)+fq.length,callEnd=c.proof.indexOf("\n  have hRetained :=",callStart);
 req("one exact63 parent application",c.proof.split(fq).length===2&&same(terms(c.proof.slice(callStart,callEnd)),d.args));
 req("all parent operand positions",M.parent_operands.length===63&&M.parent_operands.every((x,i)=>x.position===i+1&&x.name===d.args[i]&&x.supplied===d.args[i]));
 req("whole parent retained before decomposition",c.proof.indexOf("have hRetained := hWhole")<c.proof.indexOf("rcases hWhole with")&&c.proof.includes("refine ⟨hRetained, ?_, ?_, ?_⟩"));
 function take(src,name){const re=new RegExp("^(?:private )?(?:def|theorem) "+name+"\\b","m"),m=re.exec(src);if(!m)throw Error("missing "+name);const tail=src.slice(m.index+m[0].length),n=/^(?:private )?(?:def|theorem) \w+/m.exec(tail);return src.slice(m.index,n?m.index+m[0].length+n.index:src.length).trim()+"\n";}
 const copied=["ScalarColumn","scalar_column_of_equations","scalar_growing_index","back_bit","growing_balance","column_constraints","small_nine_back_next","small_a_next_upper"];
 req("exact eight copied declaration inventory",same(M.copied_declarations.map(x=>x.name),copied));
 for(const name of copied){const x=M.copied_declarations.find(v=>v.name===name);req("literal copied declaration "+name,take(s,name)===take(prior,name)&&x.body===take(prior,name)&&x.donor.computed_git_blob===I.refs.prior_source);}
 const names=["upstream_t_indices","small_low_predecessor_upper","small_upper_fifteen","small_high_growing_upper","small_e_seven_high","small_a_ten_high","small_e_sixteen_high","small_a_nine_high_false","small_high_profile_ports"];
 req("nine new small helper assessments",same(M.new_helpers.map(x=>x.name),names)&&M.new_helpers.every(x=>typeof x.assessment==="string"&&x.assessment.length>0));
 for(const name of names){const x=read(s,name);let n=0;for(const m of x.header.matchAll(/\(([^():]+) : Nat\)/g))n+=m[1].trim().split(/\s+/).length;const row=M.new_helpers.find(y=>y.name===name);req("bounded Nat helper "+name,n===row.nat_values&&n<=5);}
 req("one selected public endpoint",(s.match(/^theorem /gm)||[]).length===1&&s.includes("namespace "+I.module)&&s.includes("end "+I.module));
 req("minimal selected parent import",s.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+I.parent_module);
 req("public solver and placeholder absent",!/\b(?:omega|unfold|sorry|admit)\b/.test(c.proof)&&!/^axiom /m.test(s));
 req("current low used in all three growing equations",c.proof.includes("f (i+7)+f (i+6)+carry f (i+7)+backCarry f L (i+7)")&&c.proof.includes("a (i+7)+a (i+6)+carry a (i+7)+backCarry a (L+1) (i+7)")&&c.proof.includes("e (i+7)+e (i+6)+carry e (i+7)+backCarry e (L+2) (i+7)"));
 req("literal growing adapter current-low term",take(s,"growing_balance").includes("q i + q (i - 1) + carry q i + backCarry q L i"));
 req("parent T room is the only index inlet",c.proof.includes("upstream_t_indices L i hTRoom")&&read(s,"upstream_t_indices").header.includes("(hT : i+7<L)"));
 req("F phase upper bound precedes E/A classification",c.proof.indexOf("have hFIncoming :")>=0&&c.proof.indexOf("have hATUpper :")>c.proof.indexOf("have hFIncoming :")&&c.proof.indexOf("have hRefined :")>c.proof.indexOf("have hATUpper :"));
 req("reflected A_J nine seam explicit",c.proof.includes("have hBAT : backCarry a (L+1) (i+7)=1")&&c.proof.includes("small_nine_back_next (backCarry a (L+1) (i+7))")&&c.proof.includes("hAcJ.2.2.2.2.2.2.2.1"));
 req("original F and free-bit alternatives retained",c.result.startsWith("("+d.result+") ∧"));
 req("D17 retained and D9 not narrowed",M.D17_excluded===false&&M.D9_refinement===null&&refinement.includes("(d (i+7)=16 ∨ d (i+7)=17)")&&!refinement.includes("d (i+7)=9"));
 req("no added guard or room assumptions",M.new_guard_assumptions.length===0&&M.new_room_assumptions.length===0&&c.header===d.header);
 const starts=[...a.matchAll(/^example\b/gm)].map(x=>x.index);
 req("four explicit imported audit examples",starts.length===4);
 const ex=starts.map((start,i)=>read("theorem audit"+i+a.slice(start+"example".length,starts[i+1]===undefined?a.length:starts[i+1]),"audit"+i));
 req("first audit whole selected type",ex[0].type===c.type);
 req("audit argument counts63 and64",same(ex.map(x=>x.args.length),[63,64,64,64])&&same(M.audit_applications,[63,64,64,64]));
 const current=I.module+"."+I.endpoint,args=d.args.join(" ");
 req("complete parent audit application",ex[0].proof==="exact "+current+"\n    "+args);
 const extra=[["hHigh","d (i+7)=14 ∨ d (i+7)=16 ∨ d (i+7)=17","e (i+6)=7 ∧ a (i+6)=10",".2.1"],["hFourteen","d (i+7)=14","e (i+7)=7 ∧ (a (i+7)=6 ∨ a (i+7)=15)",".2.2.1"],["hHigh","d (i+7)=16 ∨ d (i+7)=17","e (i+7)=9 ∧ a (i+7)=8",".2.2.2"]];
 extra.forEach((x,k)=>{req("complete conditional audit "+(k+1),ex[k+1].header===d.header+"\n    ("+x[0]+" : "+x[1]+")"&&ex[k+1].result===x[2]&&ex[k+1].proof==="exact ("+current+"\n    "+args+")"+x[3]+" "+x[0]);});
 req("source and audit axioms queries",s.includes("#print axioms "+I.endpoint)&&a.includes("#print axioms "+current));
 req("audit exact selected import",a.startsWith("import "+I.module+"\n"));
 req("strict original options retained",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)&&a.includes("set_option "+x)&&p.includes("set_option "+x)));
 req("additive construction2/2/2",V.pair_count===2&&V.stage_count===2&&V.position_count===2&&V.pairs.length===2&&V.stages.length===2&&V.dependency_edits.length===0);
 for(const [sha,x] of Object.entries(V.pool)){const got=U.rawIdentity(U.utf8Encode(x.body));req("inverse whole body "+sha,recEq(got,x.record)&&sha===got.computed_git_blob);}
 for(let k=0;k<2;k++){const pair=V.pairs[k],st=V.stages[k],before=V.pool[pair.before.computed_git_blob].body,after=V.pool[pair.after.computed_git_blob].body;req("creation forward/reverse "+k,st.pair===k&&st.ordinal===k+1&&st.start_utf16===0&&before===""&&st.before_text===""&&st.after_text===after&&after.slice(st.after_text.length)===""&&recEq(st.before_record,pair.before)&&recEq(st.after_record,pair.after));}
 req("creation destinations exact",V.pairs[0].after.computed_git_blob===I.refs.source&&V.pairs[1].after.computed_git_blob===I.refs.audit);
 const pi=JSON.parse(body("parent_peer_index")),pr=JSON.parse(body("parent_peer_review"));
 req("closed parent source peer selects literal pair",[pi,pr].every(x=>x.selected.source.computed_git_blob===I.refs.parent_source&&x.selected.audit.computed_git_blob===I.refs.parent_audit));
 req("current ownership exact",I.ownership.task==="p196-r179-one-zero-t17-upstream63"&&I.ownership.fence===1&&I.ownership.announcement===13352);
 req("manual helper and interface topics complete",I.manual_helpers.length===9&&I.manual_topics.length===8);
 req("no native or observed source acceptance",I.native_result===null&&I.object===null&&I.observed_axioms===null&&Object.values(I.operations).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-root179-one-zero-t17-upstream63-source-checks-v1",status:failed.length?"FAIL_SOURCE_DATA":"PASS_SOURCE_ONLY_UNCOMPILED",selected:{source:record("source"),audit:record("audit")},checks,passed:checks.length-failed.length,failed,whole_body_observations:identities,manual_helpers:9,manual_topics:8,native_result:null,object:null,observed_axioms:null,qualification:"Text, exact-byte, complete-call and reversible-construction observations only. No Lean proof, finite diagnostic, native run or prior source gate was executed.",check_count:checks.length};
}
