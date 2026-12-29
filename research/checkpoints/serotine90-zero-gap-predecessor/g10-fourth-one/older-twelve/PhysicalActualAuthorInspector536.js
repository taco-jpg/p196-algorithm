(function inspect(I,H){
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

const un = function un(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;};
const and = function and(s){s=un(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i),s.slice(i+1)];}throw Error("No top conjunction")};
const exists = function exists(s){s=un(s);const m=/^∃ a K e J b H,/.exec(s);if(!m)throw Error("six witness");return s.slice(m[0].length)};

function lambdaApps(s,name,n,binders,body){let out="",pos=0;for(;;){let i=s.indexOf(name,pos);if(i<0)return out+s.slice(pos);out+=s.slice(pos,i);let at=i+name.length,args=[];for(let j=0;j<n;j++){while(/\s/.test(s[at]))at++;const start=at;if(s[at]==="("){let depth=0;do{if(s[at]==="(")depth++;if(s[at]===")")depth--;at++;}while(depth>0&&at<s.length);}else while(at<s.length&&/[A-Za-z0-9_'.]/.test(s[at]))at++;if(start===at)throw Error("missing argument");args.push(s.slice(start,at));}out+="((fun "+binders+" =>\n  "+body+") "+args.join(" ")+")";pos=at;}}
const definitionBody=(s,n)=>{const k=s.indexOf("def "+n);if(k<0||!/\s/.test(s[k+4+n.length]))throw Error("missing "+n);const b=s.indexOf(":=",k)+2,tail=s.slice(b),m=tail.match(/\n(?:private\s+)?(?:theorem|def)\s|\n\/--|\n#print|\nend /);return tail.slice(0,m?m.index:tail.length).trim();};
const checks=[],B=I.bodies;
const add=(name,pass,detail)=>checks.push({name,pass:Boolean(pass),detail});
const norm=s=>s.replace(/\s+/g," ").trim();
const brief=s=>({characters:s.length,...H(s)});
const project=(s,p)=>p.reduce((a,k)=>and(a)[k-1],s);
const expand=s=>{for(const[n,d]of Object.entries(I.definitions))s=lambdaApps(s,n,d.arity,d.binders,d.body);return s;};
const names=["physical_twelve_older_sixth_lower","physical_twelve_older_impossible","actual196000_terminal100_ten_one_twelve_excluded"];
const hs=[header(B.Physical,names[0]),header(B.Physical,names[1]),header(B.Actual,names[2])];
const ps=examples(B.PhysicalAudit),as=examples(B.ActualAudit),pas=examples(B.ParentAudit);
add("all18_body_identities",Object.entries(B).every(([k,s])=>H(s).git_blob===I.pins[k].git_blob),Object.fromEntries(Object.entries(B).map(([k,s])=>[k,H(s).git_blob])));
add("full12_24_23_arities",JSON.stringify(hs.map(arity))==="[12,24,23]",hs.map(arity));
add("all_six_examples",ps.length===4&&as.length===2,{physical:ps.length,actual:as.length});
for(let i=0;i<2;i++)add("raw_named_full_contract_"+i,hs[i].trim()===ps[i].trim(),brief(hs[i]));
for(let i=0;i<2;i++)add("raw_expanded_full_contract_"+i,norm(expand(hs[i]))===norm(ps[i+2]),brief(expand(hs[i])));
add("actual_named_full_contract",hs[2].trim()===as[0].trim(),brief(hs[2]));
const prior=split(header(B.Parent,"actual196000_terminal100_ten_one_fifth")),current=split(hs[2]);
add("original23_input_bytes",prior.params===current.params,brief(current.params));
add("entire_prior_named_first",un(and(current.result)[0])===un(prior.result),brief(un(prior.result)));
add("new_named_result",un(and(current.result)[1])===un(I.actual_addition),brief(un(I.actual_addition)));
const ep=split(pas[1]),ec=split(as[1]);
add("original23_expanded_inputs",ec.params===ep.params,brief(ec.params));
add("entire_prior_expanded_first",un(and(ec.result)[0])===un(ep.result),brief(un(ep.result)));
add("new_expanded_result",un(and(ec.result)[1])===un(I.actual_addition),brief(un(and(ec.result)[1])));
const oldAncestor=split(header(B.OldAncestor,"actual196000_terminal100_ten_one_ancestor_sixth")).result;
add("hOld_2_1_exact_original21",un(project(prior.result,[2,1]))===un(oldAncestor),brief(un(oldAncestor)));
const six=exists(and(oldAncestor)[1]),sw=and(six)[0],base=project(sw,[1,1,1]),growth=and(sw)[1],one=and(six)[1];
add("same_base13_ports",["Canonical (orbit 196 (T - 7)) a K","Canonical (orbit 196 (T - 8)) e J","Canonical (orbit 196 (T - 9)) b H","AncestorHistory (columnSum e J) (columnSum a K) (columnSum p L) J K L","J = H + 1","FiveSevenFourGrowingIncoming (columnSum b H) H","(iterPairs (columnSum b H) H 3).1 = L"].every(x=>base.includes(x)),brief(base));
add("same_H8_growth_ports",["(8 ≤ H ∧ 9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L)","TenElevenGrowingPorts (columnSum b H) H"].every(x=>growth.includes(x)),brief(growth));
add("same_ancestor11_selected_ports",["columnSum e J 4 = 12","carry (columnSum a K) 6 = 0","columnSum p L 5 = 11 ∧ columnSum a K 5 = 5","columnSum e J 5 = 12 ∧ carry (columnSum e J) (J - 6) = 0"].every(x=>one.includes(x)),brief(one));

add("same_actual_tuple_and_full24_call",["obtain ⟨a, K, e, J, b, H, hSame, hOne⟩ := hAncestor.2",":= hSame.1.1.1","hSame.2 hCase","(columnSum b H) (columnSum e J) (columnSum a K) u H J K L","hIncoming.1 hMapB hHistory hPorts hS4 hSelected.2.1","hSelected.2.2 hSelected.1 hQL6 hBack"].every(x=>B.Actual.includes(x)),"SAME original rows, widths, complete maps and ports.");
add("five_expansion_definitions_literal",Object.entries(I.definitions).every(([n,d])=>definitionBody((n==="TenElevenGrowingPorts"||n==="EighteenBoundary")?B.GrowingPorts:B.History,n)===d.body),Object.keys(I.definitions));
add("ordinaryB5_no_B4_zero_premise",B.Physical.includes("hB4, hBL5")&&B.Physical.includes("[hS5, hBL5, hDelay5, hB4Named, hBBack5]")&&!hs.some(h=>h.includes("carry b 4 = 0")),"Use ordinaryB5=backB4; no ordinaryB4=0 added.");
add("same_admissible_B_bound_and_bits",B.Physical.includes("(hb.2.2.1 5 h5H)")&&B.Physical.includes("(carry_bounded b H hb.2.2.1 (H - 4)")&&B.Physical.includes("(carry_bounded b H hb.2.2.1 (H - 6)"),"B5<=18 and the two binary carry guards.");
add("original_B_delayed_indices",["folded_carry_transition b H 5 h5H","folded_delay_update b H 4 h4H","folded_delay_update b H 5 h5H","folded_emission_overflow b H 5 h5H hGrow","folded_emission_overflow b H 6 h6H hGrow"].every(x=>B.Physical.includes(x)),"Indices4,5,6 active under H>=7.");
add("S_Q_original_maps_and_widths",["chain_active_indices H J K L hH hJH hKJ hLK","hMapS 6 h6K","hMapQ 6 h6L","folded_emission_no_overflow s J 6 h6J hs.2.2.2.1 hSFlat","folded_emission_overflow q K 6 h6K hQGrow"].every(x=>B.Physical.includes(x)),"K=J,L=K+1 from AncestorHistory.");
add("S_and_U_reflected6_transitions",["0 = (s 6 + carry s (J - 7)) / 10","0 = (u 6 + carry u (L - 7)) / 10","folded_carry_transition s J 6 h6J","folded_carry_transition u L 6 h6L"].every(x=>B.Physical.includes(x)),"Reflected6 uses reflected7 in both original widths.");
add("same_Q5_delay_U6_balance",["extended q K (K - 6) = 5 + carry q (K - 6)","u 6 = q 6 % 10 + 5 + carry q (K - 6)","folded_delay_update q K 5 h5K","hOlder.2.2 hU6Upper"].every(x=>B.Physical.includes(x)),"Original Q5=5,ordinaryQ6=0.");
add("unchanged_root_scalar_calls",B.Physical.includes("have hOlder := twelve_from_three_or_twelve")&&B.Physical.includes("exact twelve_source_sixth_impossible")&&!B.Physical.includes("theorem twelve_from_three_or_twelve"),"Provider source not copied or reproved.");
add("old11_matched_rows_reused",B.Actual.includes("hCurrent.2.2.2")&&B.Actual.includes("unfold OneMatchedFifthCases at hRows")&&B.Actual.includes("exact ⟨hNoEleven, hRemaining⟩"),"Complete old matched correlations retained in parent.");
add("seven_G5_values",["= 0","= 1","= 3","= 4","= 5","= 6","= 10"].every(x=>I.actual_addition.includes("columnSum g W 5 "+x))&&!I.actual_addition.includes("columnSum g W 5 = 12"),I.actual_addition);
add("all_three_corrected_parent_opens",["Earlier000SecondColumn","Earlier000TenNineThirdScalar","Earlier000AncestorFourthScalar"].every(n=>B.ActualAudit.includes("open P196.Direct196Nongrowth."+n+"\n")),"Selected0c5e namespace repair inherited.");
add("expanded_history_iterPairs_open",B.PhysicalAudit.includes("open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization"),"Expanded imported history has original iterPairs namespace.");
add("zero_public_omega",!B.Physical.slice(B.Physical.indexOf("theorem "+names[0])).includes("omega")&&!B.Actual.slice(B.Actual.indexOf("theorem "+names[2])).includes("omega"),"Only private small Nat contexts use omega.");
add("no_placeholders_or_new_axioms",["Physical","PhysicalAudit","Actual","ActualAudit"].every(k=>!/(?:\bsorry\b|\badmit\b|\baxiom\b|native_decide)/.test(B[k])),"Source-only inspection, no Lean claim.");
add("all_print_axiom_endpoints",names.every(n=>B.Physical.includes("#print axioms "+n)||B.Actual.includes("#print axioms "+n))&&names.every(n=>B.PhysicalAudit.includes("."+n+"\n")||B.ActualAudit.includes("."+n+"\n")),names);
add("fixed_source_options",["Physical","PhysicalAudit","Actual","ActualAudit"].every(k=>B[k].includes("set_option autoImplicit false")&&B[k].includes("set_option Elab.async false")&&B[k].includes("set_option maxRecDepth 10000")),"No native cap or verification policy changed.");
return {schema:"p196.g4-one-twelve-author-first.v1",status:"SOURCE_TEXT_API_COMPARISON_ONLY",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,parser_calls:0,provider_edits:0};
})
