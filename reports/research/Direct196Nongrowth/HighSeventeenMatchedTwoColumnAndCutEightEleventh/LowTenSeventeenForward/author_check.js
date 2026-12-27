function check(I){
const H=new Function(I.hash_helper+";return {utf8,sha256,gitBlob};")();
const P=new Function(I.parser+";return {decl,compact};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const checks=[], findings=[];function ok(id,yes,evidence){checks.push({id,pass:!!yes,evidence});if(!yes)throw Error("CHECK "+id);}
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
for(const[n,f]of Object.entries(I.outputs))ok("output-pin-"+n,JSON.stringify(pin(f.raw))===JSON.stringify(f.pin),pin(f.raw));
const B=I.build_input,O=I.outputs,ds=P.decl(O.source.raw,B.endpoint),da=P.decl(O.audit.raw,"full_type");
ok("full7-names",JSON.stringify(ds.names)===JSON.stringify(["f","L","hf","hRoom","hPrefix","hEight","hNinth"]),ds.names);
ok("source-domain",P.compact(ds.domain)===P.compact(B.domain),ds.domain);
ok("source-result",P.compact(ds.result)===P.compact(B.result),ds.result);
ok("literal-audit-domain",P.compact(ds.domain)===P.compact(da.domain),da.domain);
ok("literal-audit-result",P.compact(ds.result)===P.compact(da.result),da.result);
ok("audit-full-application",da.body.includes(B.endpoint+" f L hf hRoom hPrefix hEight hNinth"),da.body);
for(const n of B.helper_names)ok("literal-helper-"+n,block(O.source.raw,"private theorem "+n)===block(B.donor.raw,"private theorem "+n),pin(block(O.source.raw,"private theorem "+n)));
ok("whole-proof",P.compact(ds.body)===P.compact(B.proof),pin(ds.body));
for(const n of ["column_equation","next_column_overflow_interior","next_column_no_overflow","carry_bounded","folded_carry_transition","output_bounded"])ok("foundation-api-"+n,B.foundation.raw.includes(n),n);
for(const o of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ok("options-"+o,O.source.raw.includes(o)&&O.audit.raw.includes(o),o);
ok("ordinary-proof",!/(sorry|admit|native_decide|by_contra)/.test(O.source.raw),"ordinary analytic Lean; no native run");
ok("old-public-call",O.source.raw.includes("GroupThreeSevenTenElevenFuture.seven_ten_eleven_future_guard_restriction"),B.existing_peer);
const br=(x,b)=>Math.floor((x+b)/10), lo=br, gr=(x,l,p,b)=>(x+l)%10+(p+b)%10, ng=(x,l,b)=>(x+l)%10+(x+b)%10;
function guard(a,s,t){return a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));}
const records=[];
for(let f9=0;f9<=3;f9++)for(let bits=0;bits<64;bits++){
const [ab10,eb10,db10,ub10,rb10,qb10]=Array.from({length:6},(_,i)=>(bits>>i)&1);
const a8=9,a9=f9+8,al9=0,ab9=br(a9,ab10),ab8=br(a8,ab9);
const e8=gr(a8,0,0,ab8),e9=gr(a9,al9,a8,ab9),el9=lo(e8,0),eb9=br(e9,eb10),eb8=br(e8,eb9);
const d8=gr(e8,0,7,eb8),d9=gr(e9,el9,e8,eb9),dl9=lo(d8,1),db9=br(d9,db10),db8=br(d8,db9);
const u7=db8,u8=ng(d8,1,db9),u9=ng(d9,dl9,db10),ul9=lo(u8,0),ub9=br(u9,ub10),ub8=br(u8,ub9);
const r7=2*u7+ub8,r8=ng(u8,0,ub9),r9=ng(u9,ul9,ub10),rl9=lo(r8,0),rb9=br(r9,rb10),rb8=br(r8,rb9);
const q7=2*r7+1+rb8,ql8=lo(q7,0),q8=ng(r8,0,rb9),q9=ng(r9,rl9,rb10),qb9=br(q9,qb10),qb8=br(q8,qb9),qb7=br(q7,qb8);
const s7=gr(q7,0,5,qb7),s8=gr(q8,ql8,q7,qb8),sl8=lo(s7,1);
records.push({f9,bits,ab9,rows:{a8,a9,e8,e9,d8,d9,u7,u8,u9,r7,r8,r9,q7,q8,q9,s7,s8,sl8},back:{ab8,ab9,eb8,eb9,db8,db9,ub8,ub9,rb8,rb9,qb7,qb8,qb9},outgoing:{ab10,eb10,db10,ub10,rb10,qb10}});
}
ok("complete-six-bit-boundary",records.length===256,{f9_values:4,independent_binary_boundary_ports:6});
let small=0,guardTests=0;
for(let z=0;z<records.length;z++){const v=records[z],r=v.rows,b=v.back;
ok("bounds-"+z,Object.values(r).every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&Object.values(b).every(x=>x===0||x===1),z);
ok("zero-A-back-branch-"+z,v.ab9!==0||r.q7>=7,z);
ok("one-A-back-frame-"+z,v.ab9!==1||(r.e8===10&&r.d8===8&&r.d9<=2&&r.u8===17&&r.u9<=5&&r.r8===14&&r.q7===4),z);
if([4,5,6].includes(r.q7)){small++;
ok("small-Q-forces-A-back-one-"+z,v.ab9===1,z);
ok("eighth-guard-obstruction-"+z,(r.s8===12||r.s8===13)&&r.sl8===1,z);
for(let sb9=0;sb9<2;sb9++)for(let tl8=0;tl8<2;tl8++)for(let tb9=0;tb9<2;tb9++){guardTests++;ok("guard8-"+z+"-"+sb9+tl8+tb9,!guard(r.s8,r.sl8+sb9,tl8+tb9),{record:z,sb9,tl8,tb9});}}
}
for(const [id,text]of Object.entries({
scope:"Only F7=10/F8=17/F9<=3 is excluded under SAME S6/S7/S8 guards.",
room:"10<=L keeps all numeral9 equations interior; no new tail value or carry premise.",
helper:"Fourteen old private blocks are literal copies from reviewed824ee.",
same:"The public oldfull5 result is applied to SAME f/L and exact iterPairs6/7.",
first:"S6/S7 only supplies Q7<=6; the new proof rules out backA9=0 analytically.",
second:"The other branch forces E8=10,D8=8,D9<=2,U8=17,U9<=5.",
third:"S8 guard forces Q8=9/backQ8=1, hence backQ9=1.",
last:"Actual U/R ninth balances force Q9<=6, hence backQ9=0.",
free:"All six reflected boundary10 bits are independently retained in supplemental DATA.",
no_replay:"No historical producer, census, graph, or author suite was rerun.",
no_realization:"Finite local assignments do not assert symmetric realization or actual196 occurrence.",
audit:"Full seven arguments and complete literal guarded conclusion occur in the imported audit.",
native:"No Lean/native/compiler/original/ref action was performed.",
dependencies:"The old source review is reused; source-only dependencies are not promoted to native acceptance.",
checks:"Author checks supplement the ordinary Lean proof; they are not an independent review."
}))findings.push({id,text});
return {schema:"p196-author-source-data-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,boundary:{total:records.length,small_Q_records:small,guard_tests:guardTests,records},native:0};}
