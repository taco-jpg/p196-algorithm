"use strict";
function reviewFourteenFourThree(I,U,G){
 const checks=[]; const C=(name,pass)=>{checks.push({name,pass:!!pass});return !!pass;};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const defs=s=>{const a=[...s.matchAll(/^(?:(?:private )?def|private theorem|theorem) ([A-Za-z0-9_]+)/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.indexOf("#print axioms",m.index)).trim()]));};
 const module="P196.Actual196NongrowthAdjacency.FourteenFourThreeSelectedPredecessor";
 const ends=[module+".actual196_three_eleven_low_third_impossible",module+".actual196_fourteen_four_three_selected_predecessor"];
 C("exact immutable source/audit pair",I.pair==="2c0393b466f2fd16d9dae0c8b9fbef9864b94f9f");
 for(const role of ["source","audit"]){const p=pin(I[role].content);C(role+" complete actual bytes",eq(p,I.pins[role])&&I[role].sha===p.git_blob);}
 C("two source imports only",eq([...I.source.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 C("single exact audit import",eq([...I.audit.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
 C("no forbidden source declarations or proof escapes",![I.source.content,I.audit.content].some(s=>/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*(?:axiom|constant)\s/m.test(s)));
 C("Lean explicit synchronous source options",I.source.content.includes("set_option autoImplicit false")&&I.source.content.includes("set_option Elab.async false")&&!I.source.content.includes("Mathlib"));
 const ds=defs(I.source.content),dd=defs(I.donor.content),donors=I.donors;
 C("exact 27 declaration inventory",Object.keys(ds).length===27&&donors.length===20&&donors.every(n=>n in ds&&n in dd));
 const donorBindings=[];for(const n of donors){C("accepted literal helper "+n,ds[n]===dd[n]);donorBindings.push({name:n,...pin(ds[n]),literal:true});}
 const donorAccepted=I.donorAcceptance.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile");
 C("saved actual donor acceptance",I.donorAcceptance.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&I.donorAcceptance.identity.run_id===51978201218&&I.donorAcceptance.checks_failed===0&&donorAccepted?.source_sha256===pin(I.donor.content).sha256&&donorAccepted.source_bytes===pin(I.donor.content).bytes&&donorAccepted.stage_receipts.length===3&&donorAccepted.stage_receipts.every(x=>x.status==="PASS"));
 C("donor standard axioms",Object.values(donorAccepted.observed_axioms).every(a=>a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 const pub={},exp={},rawpub={},rawexp={};const decls=[...I.source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...I.audit.content.matchAll(/^example\b/gm)];
 C("exact public endpoint order",eq(decls.map(m=>module+"."+m[1]),ends)&&examples.length===2);
 const callers={};function countLeading(s){let at=0,n=0;while(true){while(/\s/.test(s[at]||"")&&at<s.length)at++;if(s[at]!=="(")break;const start=++at;let d=1;while(d&&at<s.length){if(s[at]==="(")d++;if(s[at]===")")d--;at++;}const group=s.slice(start,at-1);n+=group.slice(0,group.indexOf(":")).trim().split(/\s+/).length;}return n;}
 for(let i=0;i<2;i++){const m=decls[i],e=examples[i],name=ends[i],a=m.index+m[0].length,b=e.index+e[0].length;rawpub[name]=I.source.content.slice(a,I.source.content.indexOf(":=",a));rawexp[name]=I.audit.content.slice(b,I.audit.content.indexOf(":=",b));pub[name]=rawpub[name].trim();exp[name]=rawexp[name].trim();C("complete raw proposition "+name,rawpub[name]===rawexp[name]);callers[name]=countLeading(pub[name]);C("exact caller count "+name,callers[name]===[9,13][i]);}
 C("two complete public type equalities",eq(pub,exp)&&eq(rawpub,rawexp));
 C("exact source axiom queries",eq([...I.source.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ends));
 C("exact audit axiom queries",eq([...I.audit.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ends));
 C("full explicit audit applications",I.audit.content.includes("exact "+ends[0]+" k W d hk hcanon hW h0 h1 h2")&&I.audit.content.includes("exact "+ends[1]+" k W a b d hk hcanon hW hab hbb h0 h1 h2"));
 const o=pub[ends[0]],s=pub[ends[1]],p=ds.actual196_fourteen_four_three_selected_predecessor;
 C("bounded obstruction anchored to actual196 with positive clock",o.includes("(hk : 0 < k)")&&o.includes("Canonical (orbit 196 k) d W")&&o.includes("(hW : 5 ≤ W)")&&o.includes("columnSum d W 1 = 11")&&o.includes("columnSum d W 2 ≤ 6")&&o.endsWith(": False"));
 C("selected public clock and width are retained",s.includes("(hk : 3 ≤ k)")&&s.includes("(hW : 5 ≤ W)")&&s.includes("(hab : a ≤ 1)")&&s.includes("(hbb : b ≤ 1)")&&!s.includes("6 ≤ W"));
 C("selected a forced and SAME canonical predecessor",s.includes("a = 1 ∧ ∃ r : Nat → Nat,")&&s.includes("Canonical (orbit 196 (k-1)) r W"));
 const fields=["Admissible W (columnSum r W)","carry (columnSum r W) W = 0","nextWidth (columnSum r W) W = W","nextColumns (columnSum r W) W i = columnSum d W i","= [7,6,11+5*b]","= [0,0,0,1]","= [0,0,1,1-b]"];
 for(const q of fields)C("complete SAME predecessor field "+q,s.includes(q));
 C("first width equality preserves W",p.includes("have hWL : W = L := by\n    simpa only [nextWidth,if_pos hrng] using hrwidth.symm\n  subst hWL"));
 C("second width equality preserves W",p.includes("have hWN : W = N := by\n          simpa only [nextWidth,if_pos hsng] using hswidth.symm\n        subst hWN"));
 C("time decrement uses actual second predecessor",p.includes("actual_predecessor (k-1) W r")&&p.includes("rw [htime2] at hs")&&p.includes("(k-2) W s (by omega) hs hW hs0 hs1 hs2low"));
 C("growing residual contradiction uses exact same s,N",p.includes("growing_seven_two_impossible (columnSum s N) N has hN hsg"));
 C("final constructor contains all exact same witness fields",p.includes("exact ⟨ha1,r,hr,har,hrng,hrwidth,hrcols,hrp,hrl,hrh⟩"));
 const ng=(x,lo,hi,y,l,h)=>x<=18&&l<=1&&h<=1&&l===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(l+hi)===2*x+lo+h;
 const diagnostic={first:{tested:0,antecedents:0,counterexamples:[]},second:{tested:0,antecedents:0,counterexamples:[]}};
 for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)for(let b=0;b<=1;b++){
  diagnostic.second.tested++;if(ng(x,1,0,1+5*b,l,h)){diagnostic.second.antecedents++;if(!(x===2*b&&l===0&&h===b))diagnostic.second.counterexamples.push({x,l,h,b});}
  for(let a=0;a<=1;a++){diagnostic.first.tested++;if(ng(x,0,a,3+9*b,l,h)){diagnostic.first.antecedents++;if(!(x===1+10*a+5*b&&l===a&&h===1-b))diagnostic.first.counterexamples.push({x,l,h,a,b});}}
 }
 C("new scalar first finite diagnostic only",diagnostic.first.tested===304&&diagnostic.first.antecedents===4&&diagnostic.first.counterexamples.length===0);
 C("new scalar second finite diagnostic only",diagnostic.second.tested===152&&diagnostic.second.antecedents===2&&diagnostic.second.counterexamples.length===0);
 const failed=checks.filter(x=>!x.pass),bindings={};for(const r of ["source","audit"])bindings[r]={commit:I.pair,path:I.paths[r],...I.pins[r],git_blob_sha1:I.pins[r].git_blob};
 return{schema:"p196-independent-source-api-review-v1",status:failed.length?"BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"Root95 / root",source_author:"R134 / root/verification_access",reviewed_commit:I.pair,module,endpoints:ends,...bindings,imports:["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"],full_public_types:pub,full_expanded_types:exp,raw_public_types:rawpub,raw_expanded_types:rawexp,full_expanded_audit_matches_public_type_byte_for_byte:!failed.length,explicit_argument_counts:callers,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed.map(x=>x.name),checks,donor_reuse:{pair:"e4f23b3ad00514e61411bec5047c9d4090eaa231",original_native_run:51978201218,evidence:"6cf124d4f520050f9b9ee4775b26fe5dc6cf4376",private_bodies:donorBindings,accepted_proof_reexecution:false},new_scalar_diagnostics:{status:"FINITE_DIAGNOSTIC_NOT_LEAN_ACCEPTANCE",bounds:"x=0..18; each l,h,a,b=0..1; exact NgCell predicate with fixed emitted columns",predicate:ng.toString(),...diagnostic},findings:I.findings,native_acceptance:false,operations:{native:0,original_endpoints:0,binary_reads:0,accepted_proof_replays:0},P196_status:"UNDECIDED"};
}
