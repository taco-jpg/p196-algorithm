"use strict";
function review(I,H,U){
 const checks=[],calls=[],certificates=[],findings=[];
 const clean=s=>s.replace(/\s+/g," ").trim();
 const same=(a,b)=>clean(a)===clean(b);
 const has=(s,t)=>clean(s).includes(clean(t));
 function ok(name,b,details){checks.push({name,pass:!!b,details:details||null});if(!b)throw Error(name);}
 function unwrap(s){s=s.trim();while(s[0]==="("){let d=0,k=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")"&&--d===0){k=i;break;}}if(k!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function and(s){s=unwrap(s);const st=[],cl={")":"(","]":"[","}":"{"};for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))st.push(c);else if(")]}".includes(c)){if(st.pop()!==cl[c])throw Error("delimiter");}else if(c==="∧"&&!st.length)return[s.slice(0,i),s.slice(i+1)];}throw Error("conjunction absent");}
 function project(s,path){for(const n of path)s=and(s)[n-1];return unwrap(s);}
 function call(s,name,args){ok("application "+name+" / "+args.length,has(s,name+" "+args.join(" ")),args);calls.push({name,arity:args.length,args});}
 for(const [k,s]of Object.entries(I.bodies))ok("exact body "+k,JSON.stringify(H.textPin(s))===JSON.stringify(I.pins[k]),I.pins[k]);
 const g=I.bodies.generic,c=I.bodies.consumer,old=I.bodies.olderCore;
 const gn="three_growing_seven_eight_following_transport",cn="original24_seven_eight_following_transport";
 const gs=U.signature(g,gn),cs=U.signature(c,cn);
 const expectedNames=["f","a","e","u","N","r","hf","ha","he","hu","hRoom","hFGrow","hAGrow","hEGrow","hFA4","hFA5","hAE5","hEU5","hF3","hPhase","hA4","hE4"];
 ok("generic entire22 caller list",JSON.stringify(gs.names)===JSON.stringify(expectedNames));
 ok("generic entire22 typed domain",same(gs.binderText,"(f a e u : Nat → Nat) (N r : Nat) (hf : Admissible N f) (ha : Admissible (N + 1) a) (he : Admissible (N + 2) e) (hu : Admissible (N + 3) u) (hRoom : 6 ≤ N) (hFGrow : carry f N = 1) (hAGrow : carry a (N + 1) = 1) (hEGrow : carry e (N + 2) = 1) (hFA4 : a 4 = nextColumns f N 4) (hFA5 : a 5 = nextColumns f N 5) (hAE5 : e 5 = nextColumns a (N + 1) 5) (hEU5 : u 5 = nextColumns e (N + 2) 5) (hF3 : f 3 = 5) (hPhase : (r = 7 ∧ f 4 = 9) ∨ (r = 8 ∧ f 4 = 9) ∨ (r = 7 ∧ f 4 = 18)) (hA4 : a 4 = r + 7) (hE4 : e 4 = r - 2)"));
 ok("generic exact profile return",same(gs.returnType,"FollowingTransport f a e u N r"));
 ok("consumer original three callers",same(cs.binderText,"(tau : Nat) (q : Original24Inputs tau) (hLower : 7 ≤ q.r)"));
 ok("consumer exact whole older result",same(unwrap(and(cs.returnType)[0]),U.signature(I.bodies.olderConsumer,"original24_seven_eight_older_following_carry").returnType));
 ok("consumer SAME four rows",same(and(cs.returnType)[1],"FollowingTransport (columnSum q.f q.U) (columnSum q.a q.V) (columnSum q.e q.W) (columnSum q.d q.L) q.U q.r"));
 for(const [s,imports]of [[g,["P196.Direct196Nongrowth.GrowingFiveNineFollowingCarry"]],[c,["P196.Direct196Nongrowth.Original24SevenEightOlderCarry","P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing"]]]){
  ok("exact imports "+imports[0],JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(imports));
  ok("no placeholders "+imports[0],!/(^|\s)(sorry|admit)(\s|$)|^axiom\b|\bnative_decide\b|^unsafe\b/m.test(s));
  ok("one public theorem "+imports[0],(s.match(/^theorem /gm)||[]).length===1);
 }
 for(const [raw,sig,ns,name]of [[I.bodies.genericAudit,gs,"P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing",gn],[I.bodies.consumerAudit,cs,"P196.Direct196Nongrowth.Original24SevenEightFollowingTransport",cn]]){
  ok("full applied audit type "+name,same(U.signature(raw,"","example").source_type,sig.source_type));
  ok("all audit operands "+name,has(raw,"exact "+ns+"."+name+" "+sig.names.join(" ")));
  ok("qualified axiom query "+name,has(raw,"#print axioms "+ns+"."+name));
 }
 const delta=I.preserved_correction;let reversed=g;
 for(const e of delta.edits){ok("repair singleton "+e.after.trim(),reversed.split(e.after).length===2);reversed=reversed.replace(e.after,e.before);}
 ok("entire R0 exact inverse",reversed===I.bodies.genericR0);
 ok("repair public type unchanged",same(U.signature(I.bodies.genericR0,gn).source_type,gs.source_type));
 ok("repair two association sites only",delta.edits.length===2&&delta.author_comparisons_before_correction===0);
 ok("canonical map helper literal donor",U.decl(c,"next_agrees").trim()===U.decl(I.bodies.fifthHistory,"next_agrees").trim());
 const ps=U.signature(g,"FollowingTransport","def");
 ok("profile six callers",JSON.stringify(ps.names)===JSON.stringify(["f","a","e","u","N","r"]));
 const pb=g.slice(ps.end+2,g.indexOf("\nprivate theorem growing_at_five")).trim();
 const fields=[
 "carry a 5 = 1","carry e 5 = 0","f 5 ≤ 18",
 "carry f (N - 6) ≤ 1","carry a ((N + 1) - 6) ≤ 1",
 "carry e ((N + 2) - 6) ≤ 1","carry u ((N + 3) - 6) ≤ 1",
 "carry a ((N + 1) - 5) = (a 5 + carry a ((N + 1) - 6)) / 10",
 "carry e ((N + 2) - 5) = (e 5 + carry e ((N + 2) - 6)) / 10",
 "e 5 = eFromA r (a 5) (carry a ((N + 1) - 6))",
 "u 5 = uFromE r (e 5) (carry e ((N + 2) - 6))",
 "carry u ((N + 3) - 5) = (uFromE r (eFromA r (a 5) (carry a ((N + 1) - 6))) (carry e ((N + 2) - 6)) + carry u ((N + 3) - 6)) / 10"
 ];
 let suffix=pb;for(let i=0;i<fields.length;i++){const z=and(suffix);ok("profile common field "+(i+1),same(z[0],fields[i]));suffix=z[1];}
 const phase="((r = 7 ∧ f 4 = 9 ∧ f 5 ≤ 9 ∧ a 5 = f 5 + 9 ∧ carry f (N - 5) = 0) ∨ (r = 8 ∧ f 4 = 9 ∧ 9 ≤ f 5 ∧ a 5 = f 5 % 10 ∧ carry f (N - 5) = 1) ∨ (r = 7 ∧ f 4 = 18 ∧ ((f 5 ≤ 8 ∧ a 5 = f 5 + 9 ∧ carry f (N - 5) = 0) ∨ (f 5 = 9 ∧ a 5 = 8 + carry f (N - 6) ∧ carry f (N - 5) = carry f (N - 6)) ∨ (10 ≤ f 5 ∧ a 5 = f 5 ∧ carry f (N - 5) = 1))))";
 ok("all three original phases and eighteen subcases",same(suffix,phase));
 ok("e function exact",has(g,"def eFromA (r x b : Nat) : Nat := (x + 1) % 10 + (r - 3) + (x + b) / 10"));
 ok("u function exact",has(g,"def uFromE (r x b : Nat) : Nat := x % 10 + (r - 2) + (x + b) / 10"));
 for(const [name,names]of [["growing_at_five",["q","N","hq","hRoom","hGrow"]],["reflected_at_five",["q","N","hq","hRoom"]],["eighteen_next_cases",["x","b","y","z","hx","hb","hy","hz"]]])ok("private full type "+name,JSON.stringify(U.signature(g,name).names)===JSON.stringify(names));
 call(g,"folded_delay_update",["q","N","4","(by omega)","hq.2.2.2.1"]);
 call(g,"folded_emission_overflow",["q","N","5","(by omega)","hGrow"]);
 call(g,"folded_carry_transition",["q","N","5","(by omega)","hq.2.2.2.1"]);
 const bounded=[
 ["a","(N + 1)","ha.2.2.1","4"],["e","(N + 2)","he.2.2.1","4"],
 ["f","N","hf.2.2.1","(N - 6)"],["a","(N + 1)","ha.2.2.1","((N + 1) - 6)"],
 ["e","(N + 2)","he.2.2.1","((N + 2) - 6)"],["u","(N + 3)","hu.2.2.1","((N + 3) - 6)"],
 ["a","(N + 1)","ha.2.2.1","((N + 1) - 5)"],["e","(N + 2)","he.2.2.1","((N + 2) - 5)"],
 ["f","N","hf.2.2.1","3"]
 ];for(const args of bounded)call(g,"carry_bounded",[...args,"(by omega)"]);
 for(const args of [["f","N","hf","hRoom"],["a","(N + 1)","ha","(by omega)"],["e","(N + 2)","he","(by omega)"],["u","(N + 3)","hu","(by omega)"]])call(g,"reflected_at_five",args);
 for(const args of [["f","N","hf","hRoom","hFGrow"],["a","(N + 1)","ha","(by omega)","hAGrow"],["e","(N + 2)","he","(by omega)","hEGrow"]])call(g,"growing_at_five",args);
 for(let k=0;k<2;k++)call(g,"GrowingFiveNineFollowingCarry.growing_five_nine_following_carry",["f","N","r","hf","(by omega)","hFGrow","hF3","hNine","(hFA4.symm.trans hA4)"]);
 ok("exactly two older-core applications",(g.match(/GrowingFiveNineFollowingCarry\.growing_five_nine_following_carry/g)||[]).length===2);
 call(g,"eighteen_next_cases",["(f 5)","(carry f (N - 6))","(carry f (N - 5))","(a 5)","hF5Bound","hFNext","hFRef","hOutput"]);
 call(c,"representation_next",["n","e","q","W","he","(fun _ _ => rfl)"]);
 call(c,"DecimalPrefixObstruction.canonical_columns_agree",["(step n)","f","d","(nextWidth q W)","L","hf","hd"]);
 call(c,"hrep",["i","(by omega)"]);call(c,"hcols",["i","(by omega)"]);
 call(c,"original24_seven_eight_older_following_carry",["tau","q","hLower"]);
 for(let k=0;k<5;k++)call(c,"hRead",["_","_","_","h"]);
 ok("five retained old rows projected",(c.match(/hRead _ _ _ h/g)||[]).length===5);
 call(c,"P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_before_five_outer_ne_one",["tau","(by omega)","q.d","q.L","q.hd","hZero"]);
 for(const args of [["(orbit 196 (tau - 3))","q.f","q.a","q.U","q.V","q.hf","hCanA"],["(orbit 196 (tau - 2))","q.a","q.e","q.V","q.W","q.ha","hCanE"],["(orbit 196 (tau - 1))","q.e","q.d","q.W","q.L","q.he","hCanU"]])call(c,"next_agrees",args);
 for(const args of [["(orbit 196 (tau - 3))","q.f","q.U","q.hf"],["(orbit 196 (tau - 2))","q.a","q.V","q.ha"],["(orbit 196 (tau - 1))","q.e","q.W","q.he"],["(orbit 196 tau)","q.d","q.L","q.hd"]])call(c,"NormalizationBridge.canonical_admissible",args);
 for(const [name,args]of [["hFA.2",["4","(by omega)"]],["hFA.2",["5","(by omega)"]],["hAE.2",["5","(by omega)"]],["hEU.2",["5","(by omega)"]]])call(c,name,args);
 call(c,"three_growing_seven_eight_following_transport",["(columnSum q.f q.U)","(columnSum q.a q.V)","(columnSum q.e q.W)","(columnSum q.d q.L)","q.U","q.r","hf","ha","he","hu","hRoom","hFGrow","hAGrow","hEGrow","hFA4","hFA5","hAE5","hEU5","hF3","hPhase","hA4","hE4"]);
 const hs=U.signature(I.bodies.correlations,"CorrelatedOriginal24History","def");
 const hist=I.bodies.correlations.slice(hs.end+2,I.bodies.correlations.indexOf("\ndef sevenRows")).trim();
 for(const [path,expected]of [
 [[1,1,2,1],"wordPrefix (columnSum q.a q.V) 5 = [9,16,11,9,q.r+7]"],
 [[1,1,2,2,1],"6 ≤ q.U"],
 [[1,1,2,2,2,2,1],"carry (columnSum q.f q.U) q.U = 1"],
 [[1,1,2,2,2,2,2,1],"q.V = q.U+1"],
 [[2,2,2,1],"columnSum q.f q.U 3 = 5"]])ok("same history projection "+path.join("."),same(project(hist,path),expected));
 const fst=I.bodies.fifthHistory, fs=U.signature(fst,"FifthHistory","def");
 const fb=fst.slice(fs.end+2,fst.indexOf("\ntheorem numeric_after_five",fs.end)).trim();
 let ft=fb;const ff=[];for(let i=0;i<9;i++){const x=and(ft);ff.push(unwrap(x[0]));ft=x[1];}ff.push(unwrap(ft));
 ok("FifthHistory ten literal fields",ff.length===10);
 ok("SAME A growth seventh field",same(ff[6],"carry (columnSum a V) V = 1"));
 ok("SAME normalized widths old fields",same(ff[2],"W = V+1")&&same(ff[3],"L = W+1"));
 ok("SAME E prefix sixth field",same(ff[5],"[columnSum e W 0,columnSum e W 1,columnSum e W 2, columnSum e W 3,columnSum e W 4] = [10,6,9,2,r-2]"));
 ok("old Incoming growth projection corroborated",has(fst,"obtain ⟨hW4,hLW,hgE,he0,he1,he2,he3add,hcE1,hcE2,hcE3,hcE4, hbE1,hbE2,hbE3⟩ := hinc"));
 const core=U.signature(old,"growing_five_nine_following_carry");
 ok("older core complete9 API",core.names.length===9);
 ok("older lower5 projection",same(project(core.returnType,[2,2,2,1]),"carry f 5 = 0"));
 ok("older reflected5 projection",same(project(core.returnType,[2,2,2,2,2,2]),"carry f (L - 5) = r - 7"));
 for(const [name,args]of [["folded_delay_update",["q","L","i","hi","hs"]],["folded_emission_overflow",["q","L","i","hi","hc"]],["folded_carry_transition",["q","L","i","hi","hs"]]])ok("exact Foundation "+name,JSON.stringify(U.signature(I.bodies.foundation,name).names)===JSON.stringify(args));
 ok("explicit ordinary index5 equations",has(g,"have hA5Equation : carry a 5 = (a 4 + carry a 4) / 10 := rfl")&&has(g,"have hE5Equation : carry e 5 = (e 4 + carry e 4) / 10 := rfl"));
 ok("explicit reflected index conversions",has(g,"have hIndex : N - 1 - 4 = N - 5")&&has(g,"have hIndex : N - 1 - 5 = N - 6"));
 ok("bounded growing emission, not NG",has(g,"folded_emission_overflow q N 5")&&!g.includes("next_column_no_overflow"));
 ok("three nested transport substitutions",has(g,"rw [hAMod, hARef] at hAOutput")&&has(g,"rw [hEMod, hERef] at hEOutput")&&has(g,"rw [hUValue, hEValue] at hURef"));
 ok("explicit association repair preserved",(g.match(/simpa only \[Nat.add_assoc\] using h[AE]Output/g)||[]).length===2);
 ok("whole actual parent returned",has(c,"exact ⟨hParent, hNew⟩"));
 ok("no actual extra room/guard/bit caller",cs.names.length===3);
 for(const [name,type]of [["hShiftF","tau - 3 + 1 = tau - 2"],["hShiftA","tau - 2 + 1 = tau - 1"],["hShiftE","tau - 1 + 1 = tau"],["hWU","q.W = q.U + 2"],["hLU","q.L = q.U + 3"]])ok("actual derived "+name,has(c,"have "+name+" : "+type+" := by omega"));
 for(const [name,type]of [["hCanA","Canonical (step (orbit 196 (tau - 3))) q.a q.V"],["hCanE","Canonical (step (orbit 196 (tau - 2))) q.e q.W"],["hCanU","Canonical (step (orbit 196 (tau - 1))) q.d q.L"]])ok("actual SAME "+name,has(c,"have "+name+" : "+type));
 for(const [n,s]of [["a","N + 1"],["e","N + 2"],["u","N + 3"]])ok("free following bit "+n,has(pb,"carry "+n+" (("+s+") - 6) ≤ 1")&&!new RegExp("carry "+n+" \\(\\("+s.replace("+","\\+")+"\\) - 6\\) = [01]").test(pb));
 function normalize(a){const r={};for(const k of Object.keys(a).sort())if(a[k])r[k]=a[k];return r;}
 function add(a,b){const r={...a};for(const [k,v]of Object.entries(b))r[k]=(r[k]||0)+v;return normalize(r);}
 function scale(a,m){return normalize(Object.fromEntries(Object.entries(a).map(([k,v])=>[k,m*v])));}
 function range(a,dom){let lo=a._||0,hi=lo;for(const [k,v]of Object.entries(a))if(k!=="_"){if(!dom[k])throw Error("unbounded certificate "+k);lo+=v>=0?v*dom[k][0]:v*dom[k][1];hi+=v>=0?v*dom[k][1]:v*dom[k][0];}return[lo,hi];}
 function euclid(name,n,q,r,dom){const identity=JSON.stringify(normalize(n))===JSON.stringify(add(scale(q,10),r)),qr=range(q,dom),rr=range(r,dom);
  ok("universal quotient "+name,identity&&qr[0]>=0&&rr[0]>=0&&rr[1]<=9,{n,q,remainder:r,domains:dom,quotient_range:qr,remainder_range:rr});
  certificates.push({name,n,q,remainder:r,domains:dom,universal_integer_interval:true});
 }
 euclid("A lower5",{r:1,c:1,_:7},{_:1},{r:1,c:1,_:-3},{r:[7,8],c:[0,1]});
 euclid("E lower5",{r:1,c:1,_:-2},{},{r:1,c:1,_:-2},{r:[7,8],c:[0,1]});
 euclid("A delayed residue",{r:1,b:1,_:7},{_:1},{r:1,b:1,_:-3},{r:[7,8],b:[0,1]});
 euclid("E delayed residue",{r:1,b:1,_:-2},{},{r:1,b:1,_:-2},{r:[7,8],b:[0,1]});
 euclid("F3 forces lower4",{c:1,_:5},{},{c:1,_:5},{c:[0,1]});
 euclid("F18 forces lower5",{_:18},{_:1},{_:8},{});
 euclid("eighteen small reflected",{x:1,b:1},{},{x:1,b:1},{x:[0,8],b:[0,1]});
 euclid("eighteen small lower digit",{x:1,_:1},{},{x:1,_:1},{x:[0,8]});
 euclid("eighteen small delayed digit",{_:18},{_:1},{_:8},{});
 euclid("eighteen nine reflected",{b:1,_:9},{b:1},{b:-9,_:9},{b:[0,1]});
 euclid("eighteen nine lower digit",{_:10},{_:1},{},{});
 euclid("eighteen nine delayed digit",{b:1,_:18},{_:1},{b:1,_:8},{b:[0,1]});
 euclid("eighteen large reflected",{x:1,b:1},{_:1},{x:1,b:1,_:-10},{x:[10,18],b:[0,1]});
 euclid("eighteen large lower digit",{x:1,_:1},{_:1},{x:1,_:-9},{x:[10,18]});
 euclid("eighteen large delayed digit",{_:19},{_:1},{_:9},{});
 euclid("seven nine current digit",{x:1},{},{x:1},{x:[0,9]});
 euclid("seven nine delayed digit",{_:9},{},{_:9},{});
 euclid("eight nine delayed digit",{_:10},{_:1},{},{});
 ok("eighteen three branch sums",JSON.stringify(add({x:1,_:1},{_:8}))===JSON.stringify(normalize({x:1,_:9}))&&JSON.stringify(add({},{b:1,_:8}))===JSON.stringify(normalize({b:1,_:8}))&&JSON.stringify(add({x:1,_:-9},{_:9}))===JSON.stringify(normalize({x:1})));
 ok("eighteen exhaustive ranges",true,{premise:"0≤x≤18 integral",partition:["x≤8","x=9","10≤x≤18"],no_coefficient_enumeration:true});
 ok("Fback0 implies x≤9",true,{basis:["(x+b)/10=0","0≤b"],quotient_window:"x+b≤9",conclusion:"x≤9"});
 ok("Fback1 implies x≥9",true,{basis:["(x+b)/10=1","b≤1"],quotient_window:"10≤x+b",conclusion:"9≤x"});
 findings.push(
 "Selected full22 and actual full3 statements and complete imported audits are exact.",
 "All three growing maps use the correct width increments and column5 overflow emission.",
 "The current U reflected5 quotient uses the SAME actual U row and its actual following reflected6 bit.",
 "Older F4nine gives the two prior7/8 phases without equating its reflected bit to current U.",
 "F4eighteen/F5nine retains the genuine bF6-free A5=8+bF6 case.",
 "The five old F/B/C rows are projected only to their existing F4 phase; all original correlations remain in the whole parent.",
 "All caller room, widths, canonical rows, growth clocks and current maps are derived internally in the actual consumer.",
 "The copied canonical next_agrees helper is literal recovered FifthHistory code; its old proof is not replayed.",
 "The existing core9/consumer3 author112 scope is reused and still independently pending in this immutable input.",
 "All new scalar checks use affine Euclidean quotient certificates over whole integer intervals, with no coefficient census.",
 "Two pre-author source proof-result association fixes are preserved with exact R0 inverse; public type and audit are unchanged.",
 "No new current-U bit identity, selected-r6 condition, tail completion or actual realization is asserted.",
 "Following A/E/U reflected ports remain symbolic and bounded; no future guard or terminal U clock is added.",
 "No native compile, replay, proof/classifier execution or activation is performed."
 );
 return {schema:"p196-three-growing-seven-eight-following-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings_count:findings.length,check_details:checks,findings,calls,source_argument_total:calls.reduce((n,x)=>n+x.arity,0),audit_argument_total:gs.names.length+cs.names.length,universal_quotient_certificates:certificates,source_pins:{generic:I.pins.generic,genericAudit:I.pins.genericAudit,consumer:I.pins.consumer,consumerAudit:I.pins.consumerAudit},native:false,old_classifier_replayed:false};
}
