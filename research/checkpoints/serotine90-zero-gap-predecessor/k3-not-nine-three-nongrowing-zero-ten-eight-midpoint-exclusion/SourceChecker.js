function checkEightMidpoint(input){
const U=Function(input.pool[input.roles.utility].body+";return P196RawDataBytes;")(),D=eval("("+input.pool[input.roles.declaration_parser].body+")"),get=r=>input.pool[input.roles[r]].body,norm=s=>s.replace(/\s+/g,""),checks=[];
const add=(label,pass,detail)=>checks.push({label,pass:!!pass,...(detail?{detail}:{} )});
function outer(s){s=s.trim();while(s[0]==="("){let d=0,k=-1;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")")d--;if(!d){k=j;break;}}if(k!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function conj(s){s=outer(s);let d=0;for(let j=0;j<s.length;j++){if("([{".includes(s[j]))d++;if(")]}".includes(s[j]))d--;if(s[j]==="∧"&&!d)return[s.slice(0,j).trim(),s.slice(j+1).trim()];}throw Error("Top conjunction absent");}
function examples(a){const ms=[...a.matchAll(/^example\b/gm)];return ms.map((m,j)=>{const block=a.slice(m.index,ms[j+1]?.index??a.indexOf("#print",m.index)),cut=block.indexOf(":=");return D("theorem audit_example"+block.slice(7,cut)+" := by\ntrivial\n","audit_example");});}
function apply(text,steps){let bytes=U.utf8Encode(text);for(const x of steps){const del=U.utf8Encode(x.delete),ins=U.utf8Encode(x.insert),at=x.at_utf8;if(at<0||at+del.length>bytes.length||!U.equalBytes(bytes.slice(at,at+del.length),del))throw Error("Byte patch mismatch");const b=new Uint8Array(bytes.length-del.length+ins.length);b.set(bytes.slice(0,at));b.set(ins,at);b.set(bytes.slice(at+del.length),at+ins.length);bytes=b;}return U.utf8Decode(bytes);}
const c=JSON.parse(get("construction")),inv=JSON.parse(get("inverse")),source=get("source"),audit=get("audit"),S=D(source,c.endpoint),P=D(get("parent_source"),"global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile"),parts=conj(S.result),es=examples(audit),pf=norm(S.proof);
const ids=Object.entries(input.pool).map(([sha,x])=>{const r=U.rawIdentity(U.utf8Encode(x.body));return{sha,pass:r.computed_git_blob===sha&&r.bytes===x.record.bytes&&r.sha256===x.record.sha256};});
add("All37 complete embedded bodies authenticate",ids.length===37&&ids.every(x=>x.pass));
add("Exact selected source and unchanged full audit",input.roles.source==="23d6a0081b4df3b99a8e5e517aaa14b580e00030"&&input.roles.audit==="a3d5d36df8cf16ac1172cce9fae51e095d0626d3");
add("Original8 header literal",S.args.length===8&&norm(S.header)===norm(P.header));
add("Whole5772 first conjunct literal",norm(outer(parts[0]))===norm(outer(P.result)));
add("Parent selected existential extended only",norm(conj(P.result)[1])===norm(c.old_selected_tail)&&norm(parts[1])===norm(c.old_selected_tail+c.added_result));
add("Complete construction matches selected declaration",norm(S.result)===norm(c.full_result)&&pf===norm("by"+c.public_proof));
add("Only returned Uj8 condition added",norm(c.added_result)==="∧(columnSumpLj=8→2*j+4≤L)");
add("One exact original parent application",S.proof.split("global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile").length-1===1&&pf.includes("hParent.2pLhHistoryhElevenhcUhcThcRhZerohGTen"));
add("Same a N j and all previous fields returned",pf.includes("exact⟨a,N,ha,hWidthA,hGrowA,hActualMap")&&pf.includes("hIncoming,hLower,hUpper,hNoSix,hRemaining,hEightBound⟩"));
add("Literal copied growing-balance declaration",D(source,"exit_growing_balance").declaration===D(get("parent_source"),"exit_growing_balance").declaration);
const names=[...source.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
add("Seventeen new helpers and one literal copy",names.length===18&&names.filter(n=>n.startsWith("eight_")).length===17);
add("Public assembly has no new arithmetic solver or induction",!/\b(?:omega|aesop|simp_all|induction|decide|native_decide)\b/.test(S.proof));
add("A mirror and actual carry force incoming center",pf.includes("eight_a_mirrorLjhMid")&&pf.includes("eight_a_backNLjhWidthAhMid")&&pf.includes("hEight,hAOutput,hABNext"));
add("Physical center emission has exact nongrowing hypotheses",D(source,"eight_center_emission").args.join(",")==="q,L,j,hq,h,hz"&&D(source,"eight_center_emission").proof.includes("folded_emission_no_overflow"));
add("Eight row formulas retained",norm(D(source,"eight_row_formulas").result)==="y=17+h∧z=14+2*h+k∧w=8+4*h+2*k+n");
add("U T R center values assembled",pf.includes("hUNext:u(j+1)=18")&&pf.includes("hTNext:TuL(j+1)=16")&&pf.includes("hRNext:RuL(j+1)=14"));
add("Three reflected center bits derived from ordinary carries",["u","(TuL)","(RuL)"].every(q=>pf.includes("eight_center_back"+q+"LjhMid")));
add("Actual R-to-G finite map used",pf.includes("rw[hQMap(j+1)hNextL,hRNext,hRLow]athe")&&pf.includes("hGNext:G(j+1)=10"));
add("G current fifteen follows literal physical rows",pf.includes("hGCurrent:Gj=15")&&pf.includes("simpaonly[hBU,hBT,hBR]usinghPorts.2.2"));
add("Old width equality cleared before exact W=L substitution",pf.includes("clearhWidthsubstW")&&pf.includes("hWL:W=L:=hWidth.symm.transhWidthZero"));
add("Growing exit fifteen yields E six and both actual G carries",norm(D(source,"eight_exit_fifteen").result)==="e=6∧c=1∧b=1"&&pf.includes("eight_exit_fifteen(Ej)(carryG(j+1))(backCarryGLj)hGrowing"));
add("Actual original incoming G-to-E map retained",pf.includes("hfull.previous.original.entry.incoming_columns")&&pf.includes("rw[hMapE(j+1)hERoom.2.1]athENextEquation"));
add("E center seven comes from exact balance",pf.includes("eight_e_seven(E(j+1))hENextEquation")&&norm(D(source,"eight_e_seven").type).includes("(he:e+20=27):e=7"));
add("Same original E canonical start used",pf.includes("(orbit196(t-3+1))eellhProfile.run.start"));
add("E zero derived from original later-zero field",pf.includes("hLater(t-3+1)(Nat.lt_succ_self(t-3))(eight_e_clockthCommon.1)eellhProfile.run.start")&&!S.proof.includes("literal_carries"));
add("Adjacent actual E seven by symmetry",pf.includes("hE.2.2.2.1(j+1)hERoom.2.1")&&pf.includes("eight_e_center_mirrorelljhEllMid")&&pf.includes("hs.symm.transhENext"));
add("All three E ordinary zero carries explicitly derived",["hELNext:carryE(j+1)=0","hELSecond:carryE(j+2)=0","hELThird:carryE(j+3)=0"].every(x=>pf.includes(x)));
add("V current12 and next14 use actual nongrowing E emissions",pf.includes("hVCurrent:Vj=12")&&pf.includes("hVNext:V(j+1)=14")&&S.proof.split("folded_emission_no_overflow E ell").length-1===2);
add("Both V guard inlets are derived ones",pf.includes("eight_twelve_carry(carryVj)(carry_boundedVellhV.2.2.1j(Nat.le_of_lthERoom.1))")&&pf.includes("hVLSecond:carryV(j+2)=1"));
add("Original E guard applied at same midpoint",pf.includes("(hProfile.three(byrfl)(j+1)hERoom.2.1).1")&&pf.includes("rw[hENext,hELNext,hELSecond,hVLNext,hVLSecond]athGuardNext")&&norm(D(source,"eight_guard_conflict").header)==="(h:DoubleLowGuard702)");
add("Strict width derived without additional caller condition",pf.includes("eight_strictLjhHalf(hNoMidEighthEight)")&&S.args.length===8);
add("Full8 imported audit literal",es.length===2&&es[0].args.length===8&&norm(es[0].type)===norm(S.type));
add("Full17 imported audit literal",es[1].args.length===17&&norm(es[1].result)===norm(c.selected_consequence)&&norm(es[1].header)===norm(S.header+c.full17_binders));
add("No proof holes or unjustified axioms",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
add("Complete inverse dimensions2/15/15/16",inv.pair_count===2&&inv.stage_count===15&&inv.position_count===15&&inv.whole_body_count===16);
for(const p of inv.pairs){const before=inv.pool[p.before.computed_git_blob].body,after=inv.pool[p.after.computed_git_blob].body;add("Whole forward and reverse "+p.role,apply(before,p.stages)===after&&apply(after,p.reverse)===before&&after===get(p.role));}
return{schema:"p196-root179-eight-midpoint-first-source-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"OBSERVATION_FAILURE_SOURCE_ONLY",first_invocation:true,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,identities:ids,native_calls:0,finite_search_calls:0,ancestor_replays:0};
}
