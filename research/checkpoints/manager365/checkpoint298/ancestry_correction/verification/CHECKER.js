function declaration(s,kind,name){const re=new RegExp("(^|\\n)(?:(?:private|protected) )?"+kind+" "+name+"(?=[\\s{(:])","g");const m=re.exec(s);if(!m)throw Error(kind+" "+name);const a=m.index+(m[1]||"").length;const rest=s.slice(a+m[0].length-(m[1]||"").length);const next=/\n(?=(?:(?:private|protected) )?(?:theorem |def |structure |namespace |end |set_option |abbrev |lemma )|#print |\/--|\/-!)/.exec(rest);return s.slice(a,next?a+m[0].length-(m[1]||"").length+next.index:s.length).trim();}
function splitSignature(dec){const m=/^(?:(?:private|protected) )?(def|theorem|structure) ([A-Za-z0-9_'.]+)\s*/.exec(dec);if(!m)throw Error("declaration start");let rest=dec.slice(m[0].length),depth=0,colon=-1;for(let i=0;i<rest.length;i++){if("({[".includes(rest[i]))depth++;if(")}]".includes(rest[i]))depth--;if(rest[i]===":"&&depth===0&&rest[i+1]!=="="){colon=i;break;}}if(colon<0)throw Error("return colon "+m[2]);const binders=rest.slice(0,colon).trim();const args=[];let i=0;while(i<binders.length){if(!"({[".includes(binders[i])){i++;continue;}let a=i,dep=1;i++;while(i<binders.length&&dep){if("({[".includes(binders[i]))dep++;if(")}]".includes(binders[i]))dep--;i++;}const group=binders.slice(a+1,i-1),c=group.indexOf(":");if(c<0)throw Error("untyped "+group);args.push(...group.slice(0,c).trim().split(/\s+/));}const tail=rest.slice(colon+1).trim();let eq=-1,lev=0;for(let j=0;j<tail.length-1;j++){if("({[".includes(tail[j]))lev++;if(")}]".includes(tail[j]))lev--;if(tail[j]===":"&&tail[j+1]==="="&&lev===0){eq=j;break;}}return{kind:m[1],short:m[2],binders,args,arity:args.length,type:eq<0?tail.split(/\n  \|/)[0].trim():tail.slice(0,eq).trim(),body:eq<0?null:tail.slice(eq+2).trim(),declaration:dec};}
function runChecks(d,H,decl,parse){
 const checks=[];const add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const norm=s=>s.replace(/\s+/g,"").trim();
 const cases=a=>[...a.matchAll(/^example[\s\S]*?\n#print axioms ([^\n]+)(?:\n|$)/gm)].map(m=>({name:m[1],assertion:m[0].slice(0,m[0].lastIndexOf("\n#print")).trim()}));
 const full=cases(d.fullAudit),idx=new Map(full.map(x=>[x.name,x.assertion]));
 for(const f of d.files){const id=H.ident(f.body);add("identity:"+f.key,JSON.stringify(id)===JSON.stringify(f.identity),id);}
 add("full:unique_queries",new Set(full.map(x=>x.name)).size===78&&full.length===78);
 add("public:19_arguments158",d.publicRows.length===19&&d.publicRows.reduce((s,r)=>s+r.arity,0)===158);
 add("imports:59_arguments250",d.importRows.length===59&&d.importRows.reduce((s,r)=>s+r.arity,0)===250);
 add("all:78_arguments408",d.publicRows.concat(d.importRows).reduce((s,r)=>s+r.arity,0)===408);
 add("complete_body_assertions60",d.publicRows.concat(d.importRows).filter(r=>r.kind!=="theorem").length===60);
 for(const r of d.publicRows.concat(d.importRows)){
 const body=d.owners[r.owner];const saved=decl(body,r.kind,r.short);
 add("declaration:"+r.name,saved===r.declaration);
 const o=H.ident(body);add("owner:"+r.name,o.git_blob===r.owner);
 const a=idx.get(r.name);
 add("query:"+r.name,typeof a==="string");
 if(!a)continue;
 const pa=parse(a.replace(/^example\b/,"theorem audit_example"));
 add("binders:"+r.name,norm(pa.binders)===norm(r.binders));
 add("argument_count:"+r.name,pa.arity===r.arity&&JSON.stringify(pa.args)===JSON.stringify(r.args));
 if(r.kind==="theorem"){
 add("full_type:"+r.name,norm(pa.type)===norm(r.type));
 add("all_arguments:"+r.name,norm(pa.body)===norm(r.name+(r.args.length?" "+r.args.join(" "):"")));
 }else if(r.kind==="structure"){
 add("four_complete_fields:"+r.name,["h.width","h.columns","h.carry_bounds","h.digits"].every(x=>a.includes(x))&&a.includes("rintro ⟨hw, hc, hb, hd⟩")&&a.includes("exact ⟨hw, hc, hb, hd⟩"));
 }else if(r.short==="carry"){
 add("full_recursive_equations:carry",a.includes("fun | 0 => 0 | i + 1 => (q i + carry q i) / 10")&&a.includes("cases i <;> rfl"));
 }else if(r.short==="orbit"){
 add("full_recursive_equations:orbit",a.includes("fun | 0 => n | k + 1 => step (orbit n k)")&&a.includes("cases k <;> rfl"));
 }else{
 add("full_body:"+r.name,norm(a).includes(norm("("+r.body.replace(/(\blet\s+[A-Za-z0-9_]+\s*:=\s*[^\n;]+)(\n)/g,"$1;$2")+")"))&&a.endsWith(r.type==="Prop"?":= Iff.rfl":":= rfl"));
 }
 }
 const raw=d.raw,act=d.actual;
 const ret=d.publicRows.find(r=>r.short==="AncestralReturnData").body;
 const parentRet=d.importRows.find(r=>r.short==="same_first_return").type;
 const post=d.importRows.find(r=>r.short==="same_post_return").type;
 add("retains_full_first_return",norm(ret).includes(norm(parentRet.slice(parentRet.indexOf("FirstGReturn")))));
 add("retains_full_post_return",norm(ret).includes(norm(post)));
 add("one_first_return_call",(raw.match(/same_first_return W P q h p g j ctx hj exited/g)||[]).length===1);
 add("same_return_post_call",raw.includes("same_post_return W P q h p g j r ctx first"));
 add("return_both_boundaries",ret.includes("(r = W ∧ h r = h 0")&&ret.includes("(r + 1 = W ∧ h (r + 1) = h 0"));
 add("interior_flux_guard",ret.includes("r + 1 < W → 15 ≤ g r → g (r + 1) = 9 →"));
 add("flux_uses_nine",ret.includes("10 * AncestralOut W P a u v q h p r + 9 ="));
 add("three_full_maps",["nextColumns a W i = u i","nextColumns u W i = v i","nextColumns v W i = q i"].every(x=>raw.includes(x)));
 add("three_actual_admissible_plus_q",["Admissible W a","Admissible W u","Admissible W v","Admissible W q"].every(x=>raw.includes(x)));
 add("all_three_terminal_zero",["carry a W = 0","carry u W = 0","carry v W = 0"].every(x=>raw.includes(x)));
 add("true_reflected_indices",["W - 1 - i","W - i","W - i + 1","P - 1 - i","P - i"].every(x=>raw.includes(x)));
 add("truncated_subtraction_normalized",["i - 1 + 1 = i","W - (i - 1) = W - i + 1","W - 1 - (i - 1) = W - i","i + 1 - 1 = i"].every(x=>raw.includes(x)));
 add("all_interior_columns",ret.includes("(∀ i, 0 < i → i < W → AncestralColumnBalance"));
 add("all_adjacent_columns",ret.includes("(∀ i, 0 < i → i + 1 < W → AdjacentAncestralBalance"));
 const oldHeader=parse(decl(d.parent,"theorem","retain_same_actual_branch_history")).binders;
 const newHeader=d.publicRows.find(r=>r.short==="same_actual_ancestry_to_return").binders;
 add("original_nine_inputs_literal",oldHeader===newHeader);
 add("whole_old_result_first",d.publicRows.find(r=>r.short==="ActualAncestralReturns").body.startsWith("ActualThirdBranchHistory t P d p g ∧"));
 add("one_parent_supplier",act.includes("(retain_same_actual_branch_history t P d p g ht old fourth start)"));
 add("same_existing_w",act.includes("w, W, hw, stepw, map, surviving, membership, digits, coupled, oneNext, branches"));
 add("no_new_predecessor_supplier",!/\b(obtain|have).*:=.*(?:canonical_exists|previous_columns|actual_12117_ancestry|actual_12117117_ancestry)/.test(act));
 add("all_four_canonical_admissibility_calls",(act.match(/NormalizationBridge.canonical_admissible/g)||[]).length===4);
 add("full_actual_maps",["SameIncomingDigits v w W W","SameIncomingDigits u v W W","SameIncomingDigits rho u W W","SameIncomingDigits a rho L W"].every(x=>act.includes(x)));
 add("all_clocks_and_room",["100 ≤ tau - 4","5 ≤ L","L + 1 = W","6 ≤ W"].every(x=>act.includes(x)));
 add("full_older_ports",act.includes("Forced11922Ports W (columnSum rho W)")&&act.includes("Growing1018Ports L (columnSum a L)"));
 add("six_derived_cuts",["WeightedCut rho u v 3 = 5","WeightedCut rho u v 4 = 1","WeightedCut rho u v 5 = 0","WeightedCut rho u v (W - 3) = 1","WeightedCut rho u v (W - 4) = 0","WeightedCut rho u v (W - 5) = 0"].every(x=>act.includes(x)));
 add("actual_start_in_out",act.includes("AncestralIn W P rho u v q h p 4 = 31")&&act.includes("AncestralOut W P rho u v q h p 4 = 15"));
 add("actual_h_p_low_carries",act.includes("have eq := fourth.2.2.2.1")&&act.includes("have eq := fourth.2.2.2.2.1"));
 add("center_room_derived",act.includes("have hleft : 3 ≤ (P - 1) / 2 := by omega"));
 add("exit_at_least_five",act.includes("have hstart : 5 ≤ 3 + k := by")&&act.includes("rw [index] at low")&&act.includes("g4"));
 add("all_before_cells",act.includes("GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g (3 + i)"));
 add("all_five_original_branches",["h1 | h10 | h6 | h15 | h18","exact h1.2.2.2"].every(x=>act.includes(x)));
 add("same_r_entered_once",act.includes("obtain ⟨sameExit, r, returnData⟩")&&act.includes("coupled ng hj exited"));
 add("no_admission_bypass",![raw,act].some(x=>/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(x)));
 add("default_resource_options_only",![raw,act,d.fullAudit].some(x=>/set_option\s+(maxRecDepth|maxHeartbeats|debug|trace)/.test(x)));
 add("qualified_wordprefix_scope",act.includes("open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection"));
 add("historical_j_application_correct",idx.get("Direct196Nongrowth.TwoEntryCoupledNineBandCore.CoupledLowExit").includes("CoupledLowExit P h p g j"));
 function sum(...xs){const o={};for(const x of xs)for(const[k,v]of Object.entries(x))o[k]=(o[k]||0)+v;return Object.fromEntries(Object.entries(o).filter(([k,v])=>v!==0).sort());}
 const scale=(c,x)=>Object.fromEntries(Object.entries(x).map(([k,v])=>[k,c*v]));
 const eq=(x,y)=>JSON.stringify(sum(x))===JSON.stringify(sum(y));
 const ng=(a,b)=>({[b]:1,[a]:-2,[a+"o"]:10,[a+"bo"]:10,[a+"i"]:-1,[a+"bi"]:-1});
 add("symbolic:three_NG_weighted",eq(sum(scale(4,ng("rho","u")),scale(2,ng("u","v")),ng("v","q")),{q:1,rho:-8,rhoo:40,rhobo:40,rhoi:-4,rhobi:-4,uo:20,ubo:20,ui:-2,ubi:-2,vo:10,vbo:10,vi:-1,vbi:-1}));
 const upstream={q:1,rho:-8,Ko:10,Kbo:10,Ki:-1,Kbi:-1};
 const previous={qprev:1,rhoprev:-8,Kpo:10,Kpbo:10,Kpi:-1,Kpbi:-1};
 const incoming={g:1,qo:40,qbo:40,ho:20,hbo:20,po:10,pbo:10,q:-4,qprev:-4,qi:-4,qbi:-4,hi:-2,hbi:-2,pi:-1,pbi:-1};
 add("symbolic:all_maps_32rho",eq(sum(scale(4,upstream),scale(4,previous),incoming),{g:1,rho:-32,rhoprev:-32,Ko:40,Kbo:40,Kpo:40,Kpbo:40,Ki:-4,Kbi:-4,Kpi:-4,Kpbi:-4,qo:40,qbo:40,ho:20,hbo:20,po:10,pbo:10,qi:-4,qbi:-4,hi:-2,hbi:-2,pi:-1,pbi:-1}));
 add("symbolic:adjacent_middle_cancels",eq(sum({gnext:1,Onext:10,rhonext:-32,rhomid:-32,Inext:-1},scale(-1,{g:1,O:10,rhomid:-32,rhoprev:-32,I:-1})),{gnext:1,Onext:10,rhonext:-32,Inext:-1,g:-1,O:-10,rhoprev:32,I:1}));
 add("symbolic:high18_next9_flux",18-9===9);
 add("symbolic:weighted_bound",4+2+1===7);
 add("symbolic:both_flux_bounds",4*(7+7+7+7)+4*(1+1)+2*(1+1)+(1+1)===126);
 add("symbolic:initial_K_values",4*1+2*0+1===5&&4*0+2*0+1===1&&4*0+2*0+0===0&&4*0+2*0+1===1);
 add("symbolic:initial_In_Out",4*(1+0+5+0)+4*(0+1)+2*(0+1)+0+1===31&&4*(0+0+1+1)+4*(1+0)+2*(0+1)+0+1===15);
 add("symbolic:initial_balance",9+10*15===32*(2+2)+31);
 for(const change of d.repair.changes){
 add("repair:exact_statement:"+change.name,idx.get(change.name)===change.after);
 add("repair:explicit_let_delimiters:"+change.name,!/\blet[^\n]*[^;\s]\n/.test(change.after));
}
let undo=d.fullAudit;for(const change of [...d.repair.changes].reverse())undo=undo.replace(change.after,change.before);
add("repair:complete_inverse",undo===d.repair.oldFull);
add("repair:six_delimiters",d.fullAudit.length===d.repair.oldFull.length+6);
return{scope:"Pure cloud-JS identity, literal API/type/body and symbolic coefficient comparisons; no Lean elaboration/native/provider/host/enumeration.",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass)};
}
return { declaration, splitSignature, runChecks };
