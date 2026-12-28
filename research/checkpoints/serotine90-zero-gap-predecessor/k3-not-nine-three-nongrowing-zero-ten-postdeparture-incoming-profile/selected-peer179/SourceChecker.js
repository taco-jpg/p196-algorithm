function root179PostDepartureCheck(input){
const U=Function(input.pool[input.roles.utility].body+";return P196RawDataBytes;")();
const D=eval("("+input.pool[input.roles.declaration_parser].body+")");
const body=r=>input.pool[input.roles[r]].body,norm=s=>s.replace(/\s+/g,""),checks=[];
const add=(label,pass,detail)=>checks.push({label,pass:!!pass,...(detail?{detail}:{} )});
function outer(s){s=s.trim();while(s[0]==="("){let n=0,end=-1;for(let j=0;j<s.length;j++){if(s[j]==="(")n++;if(s[j]===")")n--;if(n===0){end=j;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function conjunction(s){s=outer(s);let n=0;for(let j=0;j<s.length;j++){if("([{".includes(s[j]))n++;if(")]}".includes(s[j]))n--;if(s[j]==="∧"&&n===0)return[s.slice(0,j).trim(),s.slice(j+1).trim()];}throw Error("No top conjunction");}
function examples(a){const ms=[...a.matchAll(/^example\b/gm)];return ms.map((m,j)=>{const block=a.slice(m.index,ms[j+1]?.index??a.indexOf("#print",m.index)),cut=block.indexOf(":=");if(cut<0)throw Error("Example proof boundary");return D("theorem audit_example"+block.slice("example".length,cut)+" := by\n  trivial\n","audit_example");});}
function apply(text,stages){let b=U.utf8Encode(text);for(const x of stages){const del=U.utf8Encode(x.delete),ins=U.utf8Encode(x.insert),at=x.at_utf8;if(!Number.isSafeInteger(at)||at<0||at+del.length>b.length||!U.equalBytes(b.slice(at,at+del.length),del))throw Error("Inverse stage mismatch");const next=new Uint8Array(b.length-del.length+ins.length);next.set(b.slice(0,at));next.set(ins,at);next.set(b.slice(at+del.length),at+ins.length);b=next;}return U.utf8Decode(b);}
const source=body("source"),audit=body("audit"),pbody=body("parent_source"),donor=body("copied_declaration_donor"),c=JSON.parse(body("construction_packet")),inv=JSON.parse(body("inverse"));
const target="global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile",parentName="global_not_nine_three_nongrowing_zero_ten_departure_half_width";
const S=D(source,target),P=D(pbody,parentName),parts=conjunction(S.result),es=examples(audit),pf=norm(S.proof);
const identities=Object.entries(input.pool).map(([sha,v])=>{const x=U.rawIdentity(U.utf8Encode(v.body));return{sha,pass:x.computed_git_blob===sha&&x.sha256===v.record.sha256&&x.bytes===v.record.bytes};});
add("All complete embedded identities",identities.every(x=>x.pass),{count:identities.length});
add("Exact selected source and audit",input.roles.source==="5772f0fc4f3f583f1ba3354138ce0aa79358eb2c"&&input.roles.audit==="1df31704541c90606bda79d38de2668f8f9763e0");
add("Original eight caller operands remain literal",S.args.length===8&&norm(S.header)===norm(P.header));
add("Whole parent is literal first conjunct",norm(outer(parts[0]))===norm(outer(P.result)));
add("Selected parent tail extended only",norm(c.old_selected_tail+c.added_result)===norm(parts[1])&&norm(parts[1])===norm(c.new_selected_tail));
add("Parent selected tail independently matches",norm(conjunction(P.result)[1])===norm(c.old_selected_tail));
add("Full source construction result and proof",norm(S.result)===norm(c.full_result)&&pf===norm("by "+c.public_proof));
add("One original parent application",S.proof.split(parentName).length-1===1&&pf.includes(parentName+"tellWdeghCommonhK3"));
add("Ordered selected nine operand application",pf.includes("hParent.2pLhHistoryhElevenhcUhcThcRhZerohGTen"));
add("Same a N j returned with all old fields",pf.includes("exact⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,")&&pf.includes("j,hj4,hjL,hNot,hPrefix,hAPrev")&&pf.includes("hENot3,hENot8,hENot13,hENot18,hHalf,"));
add("Actual clocks and admissibility",pf.includes("(orbit196(t-6))pLhHistory.1")&&pf.includes("(orbit196(t-7))aNha"));
for(const name of ["exit_back_index","exit_growing_balance"])add("Literal donor declaration "+name,D(source,name).declaration===D(donor,name).declaration);
const names=[...source.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
add("Thirteen private declarations and eleven new",names.length===13&&c.new_helper_names.length===11&&c.new_helper_names.every(n=>names.includes(n)));
add("No solver or new induction in public assembly",!/\b(?:omega|simp_all|aesop|induction|native_decide|decide)\b/.test(S.proof)&&!source.includes("physical_matched_growing_offset"));
add("Room comes from inherited half width",pf.includes("post_roomsNLjhWidthAhHalf")&&D(source,"post_rooms").result.includes("j+1<N"));
add("Actual mirror and carry indices",pf.includes("hA.2.2.2.1(j+1)hRoom.1")&&pf.includes("post_mirror_indexNLjhWidthA")&&pf.includes("post_back_indexNLjhWidthA"));
add("Exact low and reflected A recurrences",pf.includes("rw[hANextLow]")&&pf.includes("folded_carry_transitionAN(j+1)hRoom.1hA.2.2.2.1"));
add("Actual finite incoming map at the required index",pf.includes("rw[hActualMap(j+1)hRoom.2.1]athGrowing")&&pf.includes("rw[hAB,hAValue,hANextLow]athGrowing"));
add("Both balances used for the incoming identity",pf.includes("hGrowinghLowEquation")&&norm(D(source,"post_incoming_identity").type).includes("(hGrow:u+10*(c+1)=a+(x+10)+1+b)(hLow:z+10*c=a+1):u=x+z+b"));
add("Output and reflected-bit bounds retain phases",pf.includes("(output_boundedA(j+1))(backCarry_boundedAN(j+1)hA.2.2.1)hIncoming"));
add("Six branch uses the full parent row predicate",pf.includes("changeZeroTenDepartureRows(uj)")&&pf.includes("rw[hSix]athSixRows")&&D(source,"post_six_ports").result.replace(/\s/g,"")==="y=14∧h=1∧k=1∧n=1");
add("First exact next balance preserves free reflected U bit",pf.includes("rw[hUOut,hBU,hUNextLow,Nat.add_zero]athUT")&&pf.includes("(backCarry_boundeduL(j+2)hu.2.2.1)hUT"));
add("Second exact next balance preserves free reflected T bit",pf.includes("rw[hTOut,hBT,hTLow]athTR")&&pf.includes("(backCarry_bounded(TuL)L(j+2)hT.2.2.1)hTR"));
add("Reflected R lower bound and final contradiction",pf.includes("folded_carry_transition(RuL)L(j+1)hRoom.2.1hR.2.2.2.1")&&pf.includes("(Nat.not_lt_of_gehRLower)(Nat.lt_succ_of_lehRUpper)"));
add("No new following E guard or caller condition",!pf.includes("actualThreeProfile")&&!pf.includes("double_guard")&&S.args.length===8);
add("Full eight imported audit",es.length===2&&es[0].args.length===8&&norm(es[0].type)===norm(S.type));
add("Full seventeen imported audit",es[1].args.length===17&&norm(es[1].header)===norm(S.header+c.full17_binders)&&norm(es[1].result)===norm(c.selected_consequence));
add("Exact two imported applications and axiom query",audit.includes(target+" t ell W d e g hCommon hK3")&&audit.includes("p L hHistory hEleven hcU hcT hcR hZero hGTen")&&audit.includes("#print axioms "+target));
add("No proof holes or introduced axioms",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
add("Complete creation inverse dimensions",inv.pair_count===2&&inv.stage_count===2&&inv.position_count===2&&inv.whole_body_count===3);
for(const p of inv.pairs){const before=inv.pool[p.before.computed_git_blob].body,after=inv.pool[p.after.computed_git_blob].body;add("Creation inverse "+p.role,apply(before,p.stages)===after&&apply(after,p.reverse)===before&&after===body(p.role));}
return{schema:"p196-root179-postdeparture-first-observations-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"OBSERVATION_FAILURE_SOURCE_ONLY",first_invocation:true,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,identities,source:input.selected.source,audit:input.selected.audit,native_calls:0,finite_search_calls:0,ancestor_replays:0};
}
