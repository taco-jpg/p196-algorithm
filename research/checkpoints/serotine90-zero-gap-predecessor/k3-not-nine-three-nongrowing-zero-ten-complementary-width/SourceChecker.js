function checkComplementaryWidth(input){
const U=Function(input.pool[input.roles.utility].body+";return P196RawDataBytes;")(),D=eval("("+input.pool[input.roles.declaration_parser].body+")"),get=r=>input.pool[input.roles[r]].body,norm=s=>s.replace(/\s+/g,""),checks=[];
const add=(label,pass,detail)=>checks.push({label,pass:!!pass,...(detail?{detail}:{})});
function outer(s){s=s.trim();while(s[0]==="("){let d=0,k=-1;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")")d--;if(!d){k=j;break;}}if(k!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function conj(s){s=outer(s);let d=0;for(let j=0;j<s.length;j++){if("([{".includes(s[j]))d++;if(")]}".includes(s[j]))d--;if(s[j]==="∧"&&!d)return[s.slice(0,j).trim(),s.slice(j+1).trim()];}throw Error("Top conjunction absent");}
function examples(a){const ms=[...a.matchAll(/^example\b/gm)];return ms.map((m,j)=>{const block=a.slice(m.index,ms[j+1]?.index??a.indexOf("#print",m.index)),cut=block.indexOf(":=");return D("theorem audit_example"+block.slice(7,cut)+" := by\ntrivial\n","audit_example");});}
function apply(text,steps){let b=U.utf8Encode(text);for(const x of steps){const del=U.utf8Encode(x.delete),ins=U.utf8Encode(x.insert),at=x.at_utf8;if(at<0||at+del.length>b.length||!U.equalBytes(b.slice(at,at+del.length),del))throw Error("Byte patch mismatch");const v=new Uint8Array(b.length-del.length+ins.length);v.set(b.slice(0,at));v.set(ins,at);v.set(b.slice(at+del.length),at+ins.length);b=v;}return U.utf8Decode(b);}
const c=JSON.parse(get("construction")),inv=JSON.parse(get("inverse")),first=JSON.parse(get("first_complete")),source=get("source"),audit=get("audit"),S=D(source,c.endpoint),F=D(get("four_source"),"global_not_nine_three_nongrowing_zero_ten_four_following_profile"),E=D(get("eight_source"),"global_not_nine_three_nongrowing_zero_ten_eight_midpoint_exclusion"),parts=conj(S.result),es=examples(audit),pf=norm(S.proof);
const ids=Object.entries(input.pool).map(([sha,x])=>{const r=U.rawIdentity(U.utf8Encode(x.body));return{sha,pass:r.computed_git_blob===sha&&r.bytes===x.record.bytes&&r.sha256===x.record.sha256};});
add("All nineteen complete input bodies authenticate",ids.length===19&&ids.every(x=>x.pass));
add("Selected source and audit exact",input.roles.source==="a442f56cfbce818d35a34890ac7d6fc3eb41ef0f"&&input.roles.audit==="32132574fba4d629d7e97ad417c482d4e8abc99f");
add("First complete bodies remain selected",first.source_body===source&&first.audit_body===audit&&first.history.prepublication_source_edits===0);
add("Original eight binder header retained from both parents",S.args.length===8&&norm(S.header)===norm(F.header)&&norm(S.header)===norm(E.header));
add("Whole four-following theorem retained as first conjunct",norm(outer(parts[0]))===norm(outer(F.result)));
add("Same four selected existential extended only",norm(conj(F.result)[1])===norm(c.four_selected_tail)&&norm(parts[1])===norm(c.four_selected_tail+"∧"+c.added_result));
add("Complete new statement and proof match construction",norm(S.result)===norm(c.full_result)&&pf===norm(c.public_proof));
add("Added conclusions are exactly eight bound, combined bound, and midpoint seven",norm(c.added_result)==="(columnSumpLj=8→2*j+4≤L)∧((columnSumpLj=4∨columnSumpLj=8)→2*j+4≤L)∧(L=2*j+3→columnSumpLj=7)");
add("Each parent applied once to original eight arguments",S.proof.split(F.name).length-1===1&&S.proof.split(E.name).length-1===1&&pf.includes(F.name+"tellWdeghCommonhK3")&&pf.includes(E.name+"tellWdeghCommonhK3"));
add("Both selected histories use identical full seventeen arguments",pf.includes("hFourParent.2pLhHistoryhElevenhcUhcThcRhZerohGTen")&&pf.includes("hEightParent.2pLhHistoryhElevenhcUhcThcRhZerohGTen"));
add("Four tuple retains all sixty-one named witness fields",pf.includes("obtain⟨"+norm(c.intake4)+"⟩")&&c.names4.length===61&&pf.includes("exact⟨"+norm(c.intake4)+",hEightBound,hCombined,hMidpointSeven⟩"));
add("Eight tuple contains separate witnesses and least-index facts",c.names8.length===61&&c.names8[0]==="a8"&&c.names8[1]==="N8"&&c.names8[13]==="k"&&c.names8[14]==="hk4"&&c.names8[16]==="hkNot"&&c.names8[17]==="hkPrefix"&&c.names8[60]==="hEightBoundK");
const unique=D(source,"least_departure_unique"),strict=D(source,"strict_width_not_midpoint");
add("Least uniqueness statement keeps both non-nine and whole lower prefixes",norm(unique.header)==="(u:Nat→Nat)(jk:Nat)(hj:4≤j)(hk:4≤k)(hnj:uj≠9)(hnk:uk≠9)(hpj:∀i,4≤i→i<j→ui=9)(hpk:∀i,4≤i→i<k→ui=9)"&&norm(unique.result)==="j=k");
add("Least uniqueness proof uses the correct opposite prefix in both inequalities",norm(unique.proof)==="byapplyNat.le_antisymm·exactNat.le_of_not_gt(funhlt=>hnk(hpjkhkhlt))·exactNat.le_of_not_gt(funhlt=>hnj(hpkjhjhlt))");
add("Uniqueness application uses common U and both full first-departure facts",pf.includes("least_departure_unique(columnSumpL)jkhj4hk4hNothkNot(funi hihij=>(hPrefixihihij).1)".replace(/\s+/g,""))&&pf.includes("(funi hihik=>(hkPrefixihihik).1)".replace(/\s+/g,"")));
add("Only the eight bound is transported by proved j=k",pf.includes("simpaonly[←hSame]usinghEightBoundK")&&!/\b(?:funext|congrArg)\b/.test(S.proof));
add("Combined bound explicitly uses four following first conjunct or transported eight",pf.includes("exact(hFollowinghFour).1")&&pf.includes("exacthEightBoundhEight"));
add("Midpoint seven splits all three retained alternatives",pf.includes("rcaseshRemainingwithhFour|hSeven|hEight")&&pf.includes("exacthSeven")&&pf.includes("strict_width_not_midpointLj((hFollowinghFour).1)hMid")&&pf.includes("strict_width_not_midpointLj(hEightBoundhEight)hMid"));
add("Strict-width helper has exactly two natural values",norm(strict.header)==="(Lj:Nat)(hstrict:2*j+4≤L)"&&norm(strict.result)==="L≠2*j+3"&&norm(strict.proof)==="byomega");
add("Exactly two private helpers and one public theorem",([...source.matchAll(/^private theorem /gm)]).length===2&&([...source.matchAll(/^theorem /gm)]).length===1);
add("Public proof contains no solver, induction, finite classifier, or arbitrary function identification",!/\b(?:omega|aesop|simp_all|induction|decide|native_decide|funext)\b/.test(S.proof));
add("Full8 imported audit literal",es.length===2&&es[0].args.length===8&&norm(es[0].type)===norm(S.type));
add("Full17 imported audit literal",es[1].args.length===17&&norm(es[1].result)===norm(c.selected_consequence)&&norm(es[1].header)===norm(S.header+c.full17_binders));
add("Exactly two direct selected parent imports",([...source.matchAll(/^import (.+)$/gm)]).map(m=>m[1]).join("|")==="P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourFollowingProfile|P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenEightMidpointExclusion");
add("No proof holes, unsafe code or declared axioms",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
add("Creation inverse dimensions two pairs two stages two positions three bodies",inv.pair_count===2&&inv.stage_count===2&&inv.position_count===2&&inv.whole_body_count===3);
for(const p of inv.pairs){const before=inv.pool[p.before.computed_git_blob].body,after=inv.pool[p.after.computed_git_blob].body;add("Exact whole forward and reverse "+p.role,apply(before,p.stages)===after&&apply(after,p.reverse)===before&&after===get(p.role));}
return{schema:"p196-root179-complementary-width-first-source-observations-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"OBSERVATION_FAILURE_SOURCE_ONLY",first_invocation:true,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,identities:ids,native_calls:0,finite_search_calls:0,ancestor_replays:0};
}
