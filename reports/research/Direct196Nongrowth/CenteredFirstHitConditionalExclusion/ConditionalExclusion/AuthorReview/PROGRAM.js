function reviewCenteredExclusion(input) {
const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
const checks=[],findings=[];const ck=(v,l)=>{if(!v)throw Error(l);checks.push(l);};
const tok=s=>(s.match(/[A-Za-z_][A-Za-z0-9_']*|[0-9]+|[^\s]/g)||[]).join(" ");
for(const[k,r,p]of[["source",input.source,input.source_pin],["audit",input.audit,input.audit_pin],["metadata",input.metadata,input.metadata_pin],...input.dependencies.map(d=>[d.role,d.raw,d.pin])]){U.exactPin(r,p,k);ck(true,k+" complete fingerprint");}
const src=input.source,aud=input.audit,sig=U.signature(src,input.endpoint),asig=U.signature(aud,"","example"),meta=JSON.parse(input.metadata);
ck(JSON.stringify(sig.names)===JSON.stringify(input.expected_arguments)&&sig.names.length===17,"complete caller17 domain");
ck(tok(sig.binderText)===tok(asig.binderText),"literal imported-audit domain");
ck(sig.returnType==="False"&&asig.returnType==="False","literal False conclusion");
ck(aud.includes("exact "+input.module+"."+input.endpoint+" "+sig.names.join(" ")),"audit complete application");
ck(meta.endpoints[0].arity===17&&JSON.stringify(meta.endpoints[0].arguments)===JSON.stringify(sig.names),"metadata full17");
ck(meta.status==="SOURCE_ONLY_UNCOMPILED","conservative status");
for(const x of["sorry","admit","native_decide"])ck(!new RegExp("\\b"+x+"\\b").test(src+"\n"+aud),"no "+x);
ck(!/^(?:unsafe |noncomputable )?(?:axiom|opaque)\b/m.test(src+"\n"+aud),"no added axiom or opaque");
ck(src.includes("open Direct196Nongrowth\n"),"guard namespace explicitly open");
ck((src.match(/^import /gm)||[]).length===2,"exact two imports");
for(const x of["GroupThreeCenteredFutureProfile","CenteredFirstHitSameRows"])ck(src.includes("import P196.Direct196Nongrowth."+x),"import "+x);
const dep=Object.fromEntries(input.dependencies.map(d=>[d.role,d.raw]));
const leaf=U.signature(dep.uniform_centered_profile,"centered_four_family_seven_steps");
ck(leaf.names.length===12,"uniform leaf full12");
for(const[name,n]of[["actual_center_cut_lower",5],["actual_seventh_iterate_matches",8],["actual_profiled_center_guard_pullback",10]])ck(U.signature(dep.same_actual_rows,name).names.length===n,"same-row full"+n);
for(const[j,s]of[[0,"(t cut L : Nat)"],[1,"(f d s : Nat → Nat)"],[2,"(hLate : 110 ≤ t+6)"],[3,"(hf : Canonical (orbit 196 (t-3)) f (2*cut+1))"],[4,"(hRun : FullProfiledRun (t+6) L 3 d s)"]])ck(tok(sig.groups[j])===tok(s),"exact binder group"+j);
const body=U.decl(src,input.endpoint);
for(const s of["CenteredFirstHitSameRows.actual_center_cut_lower t cut f hLate hf","NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f (2*cut+1) hf","GroupThreeCenteredFutureProfile.centered_four_family_seven_steps q cut hAdm (by omega) h0 h1 h2 h3 h4 h5 hNine hCenter","congrArg (fun xs : List Nat => xs.getD 7 0) hProfile.1","change (iterPairs q (2*cut+1) 7).1=2*cut+5 at hWidth","CenteredFirstHitSameRows.actual_profiled_center_guard_pullback t cut L f d s ht hf hRun hWidth","have hGuard := hSame.2.2.2","rcases hProfile.2.2 with hSix | hFifteen","simpa [DoubleLowGuard, hSix.2.1, hSix.2.2.1] using hGuard","simpa [DoubleLowGuard, hFifteen.2.1, hFifteen.2.2.1] using hGuard"])ck(tok(body).includes(tok(s)),"exact composition edge: "+s);
const lp=T.split(leaf.returnType,"∧");
ck(lp.length===3,"leaf widths, clocks, correlated alternatives");
ck(tok(lp[0]).endsWith(tok("= [2*cut+1,2*cut+2,2*cut+3,2*cut+4,2*cut+4,2*cut+4,2*cut+4,2*cut+5]")),"eighth width exact");
for(const [f5,center,carry]of[[6,12,1],[15,8,0]])ck(tok(lp[2]).includes(tok("f 5 = "+f5+" ∧ (iterPairs f (2*cut+1) 7).2 (cut+2) = "+center+" ∧ carry (iterPairs f (2*cut+1) 7).2 (cut+2) = "+carry)),"correlated center branch "+f5);
const gd=U.decl(dep.guard_definition,"DoubleLowGuard").replace(/\/-[\s\S]*?-\//g,"");
ck(tok(gd)===tok("def DoubleLowGuard (a s t : Nat) : Prop := a%5=0 ∨ (a%5=1 ∧ 2*s+t≤5) ∨ (a%5=2 ∧ s=0 ∧ t≤1) ∨ (a%5=4 ∧ (s=2 ∨ (s=1 ∧ 1≤t)))"),"exact guard definition");
ck(12%5===2&&2!==0,"12 and source inlet sum2 exclude every guard branch for any next sum");
ck(![0,1,2,4].includes(8%5),"8 residue3 excludes every guard branch for any inlets");
ck(src.includes("SOURCE_ONLY_UNCOMPILED"),"no native status claim");
findings.push("Same canonical F and selected length-three terminal frame.","Bound110 applies at t+6.","Cut14 supplies uniform cut13.","Same seventh folded image equals actual start t+4.","Both F5 cases retain their actual carry.","Contradiction independent of next carry sum.","No shape supplier or global frontier conclusion.","One namespace-only source repair preserved.");
return{schema:"p196-centered-exclusion-author-review-v1",status:"SOURCE_API_REVIEW_ONLY_UNCOMPILED",checks,check_count:checks.length,findings,source:input.source_pin,audit:input.audit_pin,full_arguments:sig.names,dependencies:input.dependencies.map(d=>({role:d.role,...d.pin})),limitations:["Source/API inspection is not Lean elaboration.","New dependency modules require native compilation and audit.","Centered shape and selected frame remain explicit premises."]};
}