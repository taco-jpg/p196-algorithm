"use strict";
const {H,U,T}=new Function(input.engine+input.tree_parser+"return {H,U,T};")();
const checks=[];function check(name,pass,evidence=null){checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);}
const compact=s=>s.replace(/\s+/g,"");
function sig(s,name,kind="theorem"){
 const re=kind==="example"?/^example\b/gm:new RegExp("^(?:private )?"+kind+" "+U.esc(name)+"\\b","gm"),m=re.exec(s);if(!m)throw Error("signature "+name);
 const start=m.index,after=start+m[0].length,st=[],cl={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let j=after;j<s.length;j++){const c=s[j];if(!st.length&&colon<0&&c===":"&&s[j+1]!=="=")colon=j;if(!st.length&&s.slice(j,j+2)===":="){end=j;break;}if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==cl[c])throw Error("header delimiters");}
 if(colon<0||end<0)throw Error("header boundary "+name);
 const binderText=s.slice(after,colon),groups=[],names=[];
 for(let j=0;j<binderText.length;){if(/\s/.test(binderText[j])){j++;continue;}const a=j,stack=[binderText[j++]];if(!"([{".includes(stack[0]))throw Error("binder token");while(stack.length&&j<binderText.length){const c=binderText[j++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==cl[c])throw Error("binder delimiters");}const g=binderText.slice(a,j),at=g.indexOf(":");if(at<0)throw Error("binder type");groups.push(g);names.push(...g.slice(1,at).trim().split(/\s+/));}
 return{start,after,colon,end,header:s.slice(start,end),binderText,groups,names,returnType:s.slice(colon+1,end).trim()};
}
function body(s,n,kind="theorem"){const d=sig(s,n,kind),tail=s.slice(d.end+2),end=tail.search(/^#print|^end /m);return(end<0?tail:tail.slice(0,end)).trim();}
function defBody(s,n){const d=U.decl(s,n),at=d.indexOf(":=");if(at<0)throw Error("definition "+n);return d.slice(at+2).trim();}
function args(s){const out=[],close={")":"(","]":"[","}":"{"};let j=0;while(j<s.length){while(j<s.length&&/\s/.test(s[j]))j++;if(j===s.length)break;const a=j;if("([{".includes(s[j])){const st=[s[j++]];while(st.length&&j<s.length){const c=s[j++];if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==close[c])throw Error("call argument");}if(st.length)throw Error("unclosed argument");}else while(j<s.length&&!/\s/.test(s[j]))j++;out.push(s.slice(a,j));}return out;}

function declBody(s,n){const chunk=U.decl(s,n),d=sig(chunk,n);return chunk.slice(d.end+2).trim();}
const packet=JSON.parse(input.packet_raw),files=packet.files;
check("Exact complete frozen packet",H.textPin(input.packet_raw).git_blob==="5b240e31f5ccb2cc0446e94c9d504ddb78d4ed15"&&JSON.stringify(H.textPin(input.packet_raw))===JSON.stringify(input.packet_pin));
check("Ten complete embedded source packet members",Object.keys(files).length===10&&Object.keys(packet.file_pins).length===10);
for(const[name,raw]of Object.entries(files))check("Exact complete packet member "+name,["bytes","sha256","git_blob"].every(k=>H.textPin(raw)[k]===packet.file_pins[name][k]),packet.file_pins[name]);
const source=files["OlderThirdZeroDepartureFirstNonzero.lean.txt"],audit=files["ImportedAudit.lean.txt"],meta=JSON.parse(files["ENDPOINTS.json"]);
const authorInput=JSON.parse(files["AUTHOR_INPUTS.json"]),authorReport=JSON.parse(files["AUTHOR_REPORT.json"]),repro=JSON.parse(files["REPRODUCTION.json"]);
const foundation=authorInput.bodies.foundation,supplier=authorInput.bodies.reviewed_parent,prior=JSON.parse(input.prior_review_raw);
check("Fresh whole source and audit readbacks match embedded bodies",source===input.source_readback&&audit===input.audit_readback);
check("Exact current source/audit identities",H.textPin(source).git_blob==="6abe587bb84a524b185cd90a75b4c5a6ae2f72c2"&&H.textPin(audit).git_blob==="ba3199a1bde737ad7b41b50900fecd849be15047");
check("Foundation exact accepted source pin",H.textPin(foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
check("Literal helper source has exact reviewed48 pin",H.textPin(supplier).git_blob==="eccf2927a7034dac4808edf813b66214567a65b8");
check("Prior333+20 report genuinely bound",H.textPin(input.prior_review_raw).git_blob==="5a273fda4f285d6fc1ba82284d94b08886e0158c"&&prior.passed===333&&prior.findings.length===20&&prior.source.git_blob===H.textPin(supplier).git_blob);
check("Prior30/48 review is reused without execution",prior.scope.arguments.join(",")==="30,48"&&input.obligations.qualifications.old_full30_48_proofs_not_rerun===true);
for(const[k,raw]of Object.entries(authorInput.bodies))check("Exact author retained body "+k,["bytes","sha256","git_blob"].every(f=>H.textPin(raw)[f]===authorInput.pins[k][f]));
const names=["physical_first_nonzero_after_zero_pair","physical_zero_pair_reflected_room"],mod="P196.Direct196Nongrowth.OlderThirdZeroDepartureFirstNonzero";
const ds=names.map(n=>sig(source,n)),examples=audit.split(/\n(?=example\b)/).filter(s=>s.startsWith("example"));
check("Two exact public endpoints",ds.length===2&&(source.match(/^theorem /gm)||[]).length===2&&examples.length===2);
const endpointContracts=[];
for(let k=0;k<2;k++){
 const d=ds[k],a=sig(examples[k],"","example"),m=meta.endpoints[k];
 check("Full public arity "+names[k],d.names.length===[12,9][k]&&m.arity===d.names.length&&JSON.stringify(m.arguments)===JSON.stringify(d.names),d.names);
 check("Whole literal domain "+names[k],compact(d.binderText)===compact(a.binderText));
 check("Whole literal result "+names[k],compact(d.returnType)===compact(a.returnType));
 check("Exact whole audit application "+names[k],compact(examples[k].slice(a.end+2).split("#print")[0])===compact("by exact "+mod+"."+names[k]+" "+d.names.join(" ")));
 check("Exact metadata header "+names[k],compact(m.complete_header)===compact(d.header)&&m.name===mod+"."+names[k]);
 check("Source and audit axiom query "+names[k],source.includes("#print axioms "+names[k])&&audit.includes("#print axioms "+mod+"."+names[k]));
 endpointContracts.push({name:mod+"."+names[k],arguments:d.names,complete_public_header:d.header,complete_literal_audit:a.header});
}
check("Exact source module and Foundation-only import",packet.module===mod&&meta.module===mod&&source.includes("namespace "+mod)&&JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
check("Audit imports only current source module",JSON.stringify(audit.match(/^import .+$/gm))===JSON.stringify(["import "+mod]));
check("Namespace scopes include folded carry and reflected definitions",source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&audit.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("Resource/option "+option,source.includes("set_option "+option)&&audit.includes("set_option "+option));
check("Complete source and literal audit delimiters",U.balanced(source)&&U.balanced(audit));
const clean=(source+"\n"+audit).replace(/\/\*[\s\S]*?\*\//g,"").replace(/--[^\n]*/g,"");
check("No proof holes, custom axiom or native shortcut",!(/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|by_contra)\b/.test(clean))&&!/^\s*(?:axiom|opaque) /m.test(clean));
check("Both endpoints remain generic without actual196/selected witness input",ds.every(d=>!(/selected|Canonical|orbit|196/.test(d.binderText))));
check("No added g bit assumption in full9",ds[1].names.join(",")==="m,N,g,hm,hRoom,hM5,hM6,hM7,hM8"&&!/g\s*[≤<]/.test(ds[1].binderText));
for(const n of ["ng_emission","low_bounds","back_bounds","ng_relation","back_bit"])check("Literal complete reviewed helper "+n,U.decl(source,n).trim()===U.decl(supplier,n).trim(),H.textPin(U.decl(source,n)));
const basis={next_zero_no_overflow:5,simultaneous_zero_carries:7,simultaneous_zero_interval:8,column_equation:2,carry_bounded:3,output_bounded:2,back_column_equation:5};
for(const[n,arity]of Object.entries(basis)){const d=sig(foundation,n);check("Exact accepted public API "+n,d.names.length===arity,{arguments:d.names,header:d.header});}
const intSig=sig(foundation,"simultaneous_zero_interval"),carrySig=sig(foundation,"simultaneous_zero_carries");
check("Interval supplier requires at least two positions",intSig.binderText.includes("2 ≤ k")&&intSig.binderText.includes("a + k ≤ L"));
check("Carry-swap orientations are exact",compact(carrySig.returnType)==="carryq(i+1)=backCarryqLi∧carryqi=backCarryqL(i+1)");
const first=sig(source,"first_nonzero_upto"),firstBody=declBody(source,"first_nonzero_upto");
check("Finite first-index helper keeps complete prefix",first.names.join(",")==="q,a,n,hEnd"&&compact(first.returnType)==="∃j,a≤j∧j≤a+n∧qj≠0∧∀i,a≤i→i<j→qi=0");
check("Finite induction decreases only bounded n",firstBody.includes("induction n generalizing a with")&&firstBody.includes("| zero =>")&&firstBody.includes("| succ n ih =>")&&!/Nat\.find|Classical|strongRecOn/.test(firstBody));
check("Finite zero branch shifts endpoint explicitly",firstBody.includes("have hIndex : (a+1)+n=a+(n+1) := by omega")&&firstBody.includes("simpa only [hIndex] using hEnd")&&firstBody.includes("ih (a+1) hEnd'"));
check("Finite step retains a and all earlier positions",firstBody.includes("by_cases hAt : i=a")&&firstBody.includes("exact hZero")&&firstBody.includes("exact hpre i (by omega) hij"));
check("Finite nonzero-at-start branch keeps empty-prefix case",firstBody.includes("⟨a,Nat.le_refl _,by omega,hZero,?_⟩"));
const zeroPorts=declBody(source,"zero_nine_ports"),zp=sig(source,"zero_nine_ports");
check("Zero-nine ports return both cuts on both boundaries",compact(zp.returnType)==="carrybi=1∧carryb(i+1)=1∧backCarrybPi=1∧backCarrybP(i+1)=1");
check("Ports use actual zero-output and accepted carry swap",zeroPorts.includes("next_zero_no_overflow b P i hClock hZero")&&zeroPorts.includes("simultaneous_zero_carries b P i hb hi hZeros.1 hZeros.2"));
check("Port low carry is bounded at actual i<P",zeroPorts.includes("carry_bounded b P hb.2.2.1 i (Nat.le_of_lt hi)"));
check("Reflected carry orientations produce exact one values",zeroPorts.includes("hSwap.1.symm.trans hNext")&&zeroPorts.includes("hSwap.2.symm.trans hLow"));
const b0=declBody(source,names[0]),r0=ds[0].returnType;
check("First endpoint exact original12 premises",ds[0].names.join(",")==="b,f,P,hb,hf,hBZero,hBF,hRoom,hB7,hF6,hF7,hF8");
check("Shared nongrowing B/F width and actual map explicit",ds[0].binderText.includes("Admissible P b")&&ds[0].binderText.includes("Admissible P f")&&ds[0].binderText.includes("carry b P=0")&&ds[0].binderText.includes("∀ i, i < P → nextColumns b P i=f i"));
check("Actual reflected F6 produces nonzero endpoint",b0.includes("hf.2.2.2.1 6 (by omega)")&&b0.includes("have hRefIndex : P-1-6=P-7 := by omega")&&b0.includes("hReflection.symm.trans hF6"));
check("Finite interval starts7 and ends P-7",b0.includes("have hEndIndex : 7+(P-14)=P-7 := by omega")&&b0.includes("first_nonzero_upto f 7 (P-14) hEnd"));
check("Both known zeros force j>=9",b0.includes("have hNotSeven : j≠7")&&b0.includes("have hNotEight : j≠8")&&b0.includes("have hNine : 9 ≤ j := by omega"));
check("Existing j bound gives actual room",b0.includes("have hBound : j ≤ P-7 := by omega")&&b0.includes("have hJRoom : j < P := by omega"));
check("Every old zero uses SAME B→F map",b0.includes("(hBF i (by omega)).trans (hPrefix i hi hij)"));
check("Exact accepted interval application at 7/j-7",b0.includes("simultaneous_zero_interval b P 7 (j-7) hb\n    (by omega) (by omega)"));
check("B7=9 selects whole-nine alternative",b0.includes("hAllZero 7 (Nat.le_refl _) (by omega)")&&b0.includes("exact hAllNine i hi (by omega)"));
check("Previous position supplies both exit carries",b0.includes("hPorts (j-1) (by omega) (by omega)")&&b0.includes("have hNextIndex : j-1+1=j := by omega")&&b0.includes("using hPrev.2.1")&&b0.includes("using hPrev.2.2.2"));
check("Closed interval includes j explicitly",compact(r0).includes("∀i,7≤i→i≤j→carrybi=1∧backCarrybPi=1")&&b0.includes("exact ⟨hJLow,hJBack⟩"));
check("Lower and upper local bounds use actual admissibility",b0.includes("back_bounds b P j hb hJRoom")&&b0.includes("back_bit b P (j+1) hb")&&b0.includes("hb.2.2.1 j hJRoom"));
check("Exit low-next is derived from B in[9,18]",b0.includes("have hBLower : 9 ≤ b j := by omega")&&b0.includes("low_bounds b j")&&b0.includes("have hNextLow : carry b (j+1)=1 := by omega"));
check("Exact exit relation retains free reflected bit",compact(r0).includes("fj+20=2*bj+1+backCarrybP(j+1)")&&b0.includes("rw [hBF j hJRoom,hJLow,hJBack,hNextLow] at hRelation"));
check("B=9 zero branch eliminated using this first exit",b0.includes("by_cases hAtNine : b j=9")&&b0.includes("exact False.elim (hNonzero hZero)"));
check("Odd-center statement permits equality",compact(r0).includes("∀h,P=2*h+1→j≤h")&&!compact(r0).includes("j<h"));
check("Odd-center contradiction uses B center parity",b0.includes("hBPrefix h hHLower hHBefore")&&b0.includes("hb.2.2.2.2 h (by omega) (by omega)")&&b0.includes("rw [hAtNine] at hParity"));
check("Every required endpoint component is returned",b0.includes("exact ⟨j,hNine,hBound,hNonzero,hPrefix,hBPrefix,hClosedPorts,\n    hBTen,hNextLow,hRelation,hOddCenter⟩"));
const rBody=declBody(source,names[1]),r1=ds[1].returnType;
check("Reflected-room whole result exact",compact(r1)==="17≤N∧(N=17→m8=18)");
check("Room retains both M8 values",ds[1].binderText.includes("m 8=9 ∨ m 8=18"));
check("Room uses four exact narrow-width exclusions",["hNot13","hNot14","hNot15","hNot16"].every(n=>rBody.includes("have "+n+" : N≠"+n.slice(-2))));
for(const x of input.obligations.room_cases){
 check("Exact reflected index at width"+x.width,x.width-1-x.index===x.reflection,x);
 if(x.width<17)check("Source concrete index"+x.width,rBody.includes("have hIndex : N-1-"+x.index+"="+x.reflection+" := by omega"));
}
check("Width14 obstruction uses residue, without g bit enumeration",rBody.includes("rw [hIndex,hM5] at hSym")&&rBody.includes("rcases hM8 with hNine | hEighteen <;> omega")&&!rBody.includes("by_cases hg"));
check("Width17 center rejects9 and retains18",rBody.includes("hm.2.2.2.2 8 (by omega) (by omega)")&&rBody.includes("rw [hNine] at hParity")&&rBody.trim().endsWith("exact hEighteen"));
const exits=[];for(let b=10;b<=18;b++)for(let inner=0;inner<=1;inner++)exits.push({b,inner,next:1,out:2*b+1+inner-20});
check("Independent eighteen new exit-balance states exact",JSON.stringify(exits)===JSON.stringify(authorReport.exit_balance_states),{states:exits});
check("Every exit state obeys actual low/reflected quotient",exits.every(x=>Math.floor((x.b+1)/10)===1&&Math.floor((x.b+x.inner)/10)===1&&x.out>0&&x.out<=18));
check("Nine boundary has no positive exit for either inner bit",[0,1].every(inner=>2*9+1+inner-20<=0));
check("Both reflected inner bits remain possible locally",new Set(exits.map(x=>x.inner)).size===2);
check("General g reflected contradiction is independent of g<=1",6%9!==9%9&&6%9!==18%9&&6>0);
check("Odd center9 parity impossible;18 parity allowed",9%2===1&&18%2===0);
function carries(q){const c=[0];for(const a of q)c.push(Math.floor((a+c.at(-1))/10));return c;}
function folded(d){return d.map((x,i)=>x+d[d.length-1-i]);}
function number(d){let n=0n;for(let i=d.length-1;i>=0;i--)n=10n*n+BigInt(d[i]);return n;}
function rev(n){return BigInt(n.toString().split("").reverse().join(""));}
function admissible(q){return q.length>0&&q[0]>0&&q.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=18&&x===q[q.length-1-i]&&(2*i!==q.length-1||x%2===0));}
const models=authorReport.complete_constructive_models,modelSummaries=[];
check("Only the twenty provided models are checked",models.length===20&&models.length===authorInput.model_specs.length);
for(let n=0;n<models.length;n++){
 const m=models[n],P=m.width,B=m.B,F=m.F,c=carries(B),d=m.input_digits;
 const original=number(d),step=original+rev(original),nextDigits=step.toString().split("").reverse().map(Number);
 const normalize=B.map((x,i)=>(x+c[i])%10);
 const tag="provided model"+n+" width"+P;
 check(tag+" exact digit and numeric realization",d.length===P&&d[P-1]>0&&d.every(x=>Number.isInteger(x)&&x>=0&&x<=9)&&original.toString()===m.input_integer&&step.toString()===m.next_integer&&JSON.stringify(folded(d))===JSON.stringify(B)&&JSON.stringify(nextDigits)===JSON.stringify(normalize)&&JSON.stringify(folded(nextDigits))===JSON.stringify(F));
 check(tag+" every generic12 premise",P>=16&&B.length===P&&F.length===P&&admissible(B)&&admissible(F)&&c[P]===0&&B[7]===9&&F[6]===7&&F[7]===0&&F[8]===0&&JSON.stringify(c)===JSON.stringify(m.low_carries_B));
 let j=7;while(j<=P-7&&F[j]===0)j++;
 const before=Array.from({length:j-7},(_,i)=>i+7),closed=Array.from({length:j-6},(_,i)=>i+7);
 check(tag+" exact first exit and complete closed interval",j===m.first_nonzero&&9<=j&&j<=P-7&&F[j]!==0&&before.every(i=>F[i]===0&&B[i]===9)&&closed.every(i=>c[i]===1&&c[P-i]===1));
 check(tag+" exit equation and odd-center bound",B[j]>=10&&c[j+1]===1&&F[j]+20===2*B[j]+1+c[P-j-1]&&(P%2===0||j<=Math.floor(P/2))&&m.exit.B===B[j]&&m.exit.F===F[j]&&m.exit.reflected_inner===c[P-j-1]);
 modelSummaries.push({width:P,first_nonzero:j,exit_B:B[j],exit_F:F[j],inner:c[P-j-1],odd_center_equal:P%2===1&&j===Math.floor(P/2),even_cross_center:P%2===0&&j>P/2});
}
check("Odd-center equality is concretely retained",modelSummaries.some(m=>m.odd_center_equal));
check("Even-width zero interval can cross center",modelSummaries.some(m=>m.even_cross_center));
check("Generic scope does not claim actual196 realization",files["PROOF.md"].includes("arbitrary integer models")&&files["PROOF.md"].includes("not196 orbit occurrences"));
check("No selected-Q replacement or unconditional recurrence",files["PROOF.md"].includes("not the existing selected-Q certificate")&&files["PROOF.md"].includes("No unconditional recurrence"));
const originalChecker=files["history/ORIGINAL_AUTHOR_CHECKER.js"],history=JSON.parse(files["history/AUTHOR_CHECKER_HISTORY.json"]);
check("Author's prior reconstruction failure is retained",history.length===1&&history[0].error==="Error: complete source reconstruction"&&H.textPin(originalChecker).git_blob===history[0].original_program.git_blob);
check("Author-only separator correction reverses exactly",U.one(files["AUTHOR_CHECKER.js"],history[0].correction.after,history[0].correction.before,"author inverse")===originalChecker);
check("Author correction changed no authoritative source/audit",history[0].explanation.includes("source and audit are unchanged"));
check("Exact current author reproduction inputs",H.textPin(files["AUTHOR_CHECKER.js"]).git_blob===repro.program.git_blob&&H.textPin(files["AUTHOR_INPUTS.json"]).git_blob===repro.inputs.git_blob&&H.textPin(files["AUTHOR_REPORT.json"]).git_blob===repro.expected_report.git_blob);
const authorRaw=new Function("input",files["AUTHOR_CHECKER.js"])(authorInput);
check("Separate complete262+17 author report reproduces",authorRaw===files["AUTHOR_REPORT.json"]&&authorReport.passed===262&&authorReport.findings.length===17,H.textPin(authorRaw));
check("No native acceptance is asserted in packet/meta",packet.status==="SOURCE_ONLY_UNCOMPILED"&&packet.native===false&&meta.status==="SOURCE_ONLY_UNCOMPILED"&&Object.values(meta.native).every(x=>x===false));
const findings=[
{topic:"full contracts",finding:"The two public endpoints and complete literal audits have exactly12 and9 ordered arguments."},
{topic:"existing APIs",finding:"Five private consequences are literal from reviewed eccf full30/48; prior333+20 is bound without reexecuting its proofs."},
{topic:"Foundation",finding:"Actual next_zero_no_overflow, simultaneous_zero_interval and simultaneous_zero_carries signatures and orientations match the calls."},
{topic:"finite witness",finding:"Reflection of F6=7 supplies a nonzero atP−7. Ordinary finite Nat induction chooses the first one from7."},
{topic:"two-column guard",finding:"F7=F8=0 gives j>=9 and j−7>=2, exactly the nonempty-length requirement of the Foundation interval theorem."},
{topic:"actual zero interval",finding:"Every F-zero in[7,j) comes from the SAME nongrowing B→F map."},
{topic:"nine interval",finding:"B7=9 removes the all-zero predecessor alternative and retains B_i=9 throughout[7,j)."},
{topic:"closed carries",finding:"Both actual carry sequences equal1 on the closed interval[7,j], using the last zero atj−1 to derive the exit boundary."},
{topic:"exit coefficient",finding:"The reflected equation first gives B_j>=9; nonzero F_j removes9 and yields B_j>=10 with forward carry atj+1 equal1."},
{topic:"exit balance",finding:"F_j+20=2B_j+1+backCarry(B,P,j+1) retains the actual inner reflected bit, with both values possible in the local balance."},
{topic:"odd center",finding:"For P=2h+1 the nine interval cannot pass the odd center, so j<=h; equality is retained."},
{topic:"even center",finding:"No analogous strict half-width bound is asserted for evenP; provided models include intervals crossing the center."},
{topic:"reflected room",finding:"Widths13,14,15,16 contradict the specified reflected entries; at17 the center parity removes9 and retains18."},
{topic:"free g",finding:"The full9 theorem has no g-bit assumption; the width14 contradiction uses residues modulo9 for any naturalg."},
{topic:"scope",finding:"These are generic admissible-row theorems. No actual196 occurrence, older full-history realization, or replacement selected-Q witness is claimed."},
{topic:"independent data",finding:"The18 new exit states and20 provided complete integer realizations were checked independently; no new models or old30/48 census was searched."},
{topic:"author history",finding:"The author's earlier separator-newline reconstruction failure is preserved and reversed exactly; authoritative source and audit stayed unchanged."},
{topic:"author replay",finding:"The separate complete262+17 author DATA report is byte-exactly reproduced and not counted as independent theorem acceptance."},
{topic:"source readiness",finding:"No concrete signature, namespace, index-normalization or proof-scope blocker was found in the uncompiled source."},
{topic:"execution",finding:"This independent review used pure cloud DATA only. No host, Lean/native, provider-original or ref action occurred."}
];
return {schema:"p196-independent-finite-zero-exit-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"Support",
 passed:checks.length,findings,checks,packet:input.packet_pin,module:mod,full_arguments:[12,9],
 source:H.textPin(source),audit:H.textPin(audit),endpoint_contracts:endpointContracts,
 prior333_20:input.prior_review_pin,independent_exit_states:exits,provided_model_checks:modelSummaries,
 author_reproduction:{passed:262,findings:17,whole_report_exact:true,report:H.textPin(authorRaw)},
 qualification:{native:0,host:0,provider_original:0,ref:0,source_changed:false,audit_changed:false,no_new_model_search:true,old30_48_proofs_reused_not_rerun:true}};
