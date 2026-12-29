function inspectG11Seventh(input, providerInput, hash) {
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

const un = function un(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;};
const and = function and(s){s=un(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i),s.slice(i+1)];}throw Error("No top conjunction")};
const exists = function exists(s){s=un(s);const m=/^∃ a K e J b H,/.exec(s);if(!m)throw Error("six witness");return s.slice(m[0].length)};

const lambdaApps=function lambdaApps(s,name,n,binders,body){let out="",pos=0;for(;;){let i=s.indexOf(name,pos);if(i<0)return out+s.slice(pos);out+=s.slice(pos,i);let at=i+name.length,args=[];for(let j=0;j<n;j++){while(/\s/.test(s[at]))at++;const start=at;if(s[at]==="("){let depth=0;do{if(s[at]==="(")depth++;if(s[at]===")")depth--;at++;}while(depth>0&&at<s.length);}else while(at<s.length&&/[A-Za-z0-9_'.]/.test(s[at]))at++;if(start===at)throw Error("missing argument");args.push(s.slice(start,at));}out+="((fun "+binders+" =>\n  "+body+") "+args.join(" ")+")";pos=at;}};
const norm=s=>s.replace(/\s+/g,"");
const result=[],check=(name,pass,detail)=>result.push({name,pass:!!pass,detail});
const b=input.bodies,p=providerInput.providers;
for(const [key,v] of Object.entries(b)){const h=hash(v.body);check("exact_"+key,h.git_blob===v.identity.git_blob&&h.sha256===v.identity.sha256&&h.bytes===v.identity.bytes,{identity:h});}
const ss=b.Scalar.body,sa=examples(b.ScalarAudit.body),ps=b.Physical.body,pa=examples(b.PhysicalAudit.body),as=b.Actual.body,aa=examples(b.ActualAudit.body);
const sn=["seven_seventh_flat_intersection","sixteen_seventh_flat_intersection"],pn="physical_eleven_eleven_seventh_flat_intersection",an="actual196000_terminal100_eleven_eleven_seventh_flat",on="actual196000_terminal100_eleven_eleven_seventh_terminal";
check("scalar_four_full_audits",sa.length===4,{count:sa.length});
for(let i=0;i<2;i++){const h=header(ss,sn[i]);check("full16_"+sn[i],h===sa[i]&&arity(h)===16,{characters:h.length,arity:arity(h)});}
const d7=def(ss,"SevenSeventhFlatRows"),d16=def(ss,"SixteenSeventhFlatRows");
check("seven_expanded_result_literal",split(sa[2]).params===split(sa[0]).params&&split(sa[2]).result.trim()===d7,"Complete seven-row DNF.");
check("sixteen_expanded_result_literal",split(sa[3]).params===split(sa[1]).params&&norm(split(sa[3]).result)===norm("("+d16+") ∧ d ≠ 18"),"Complete six-row DNF and strict output18 exclusion.");
const ph=header(ps,pn);
check("physical_full14_named",pa.length===2&&ph===pa[0]&&arity(ph)===14,{arity:arity(ph),characters:ph.length});
const oldSixth=def(p.SixthRaw.body,"ElevenElevenSixthCases"),newFlat=def(ps,"ElevenElevenSeventhFlatResult");
function expandInner(s){s=lambdaApps(s,"ElevenElevenSixthCases",3,"(u : Nat → Nat) (L g5 : Nat)",oldSixth);s=lambdaApps(s,"SevenSeventhFlatRows",7,"(a b c d x y z : Nat)",d7);s=lambdaApps(s,"SixteenSeventhFlatRows",7,"(a b c d x y z : Nat)",d16);return s;}
const expandedFlat=expandInner(newFlat);
check("physical_expanded_full_result",split(pa[1]).params===split(ph).params&&norm(un(split(pa[1]).result))===norm(expandedFlat),{expected_characters:expandedFlat.length,observed_characters:un(split(pa[1]).result).length});
const ah=header(as,an),oh=header(b.Parent.body,on),A=split(ah),O=split(oh),oldAudits=examples(b.ParentAudit.body).map(split);
check("actual_original23_header_literal",arity(ah)===23&&A.params===O.params,{arity:arity(ah)});
check("actual_full_named_and_expanded_headers",aa.length===2&&ah===aa[0]&&aa.map(split).every(t=>t.params===O.params),{arities:aa.map(arity)});
check("entire_old_named_parent",un(and(A.result)[0])===O.result.trim(),{characters:O.result.trim().length});
check("entire_old_expanded_parent",un(and(split(aa[1]).result)[0])===oldAudits[1].result.trim(),{characters:oldAudits[1].result.trim().length});
const newTail=and(A.result)[1],expandedTail=lambdaApps(newTail,"ElevenElevenSeventhFlatResult",4,"(u : Nat → Nat) (L g5 g6 : Nat)",expandedFlat);
check("actual_new_expanded_tail",norm(expandedTail)===norm(and(split(aa[1]).result)[1]),{characters:expandedTail.length});
check("actual_no_new_D7_premise",!A.params.includes("D7")&&!A.params.includes("hU6")&&!A.params.includes("hG6"),"Original23 params are already byte-compared; all new ranges are derived.");
check("physical_uses_existing_output_bound",ps.includes("hX hY hZ (hv.2.2.1 6 h6L) hA hD hAB hBC hCD"),"The repaired scalar b≤18 is supplied by unchanged Admissible L v.");
check("physical_same_raw_map",ps.includes("have hRawMap : nextColumns r L 6 = g6 := hMapG6")&&ps.includes("hRawMap.symm.trans h"),"Original whole3-step output at6 is transported once.");
check("physical_active_reflected_indices",ps.includes("Nat.lt_of_lt_of_le (by decide : 6 < 7) hL")&&ps.includes("folded_carry_transition u L 6 h6L")&&ps.includes("folded_carry_transition r L 6 h6L"),"Index6 active; reflected subtractions normalize L−1−6 toL−7.");
check("reused_private_U_V_helpers",ps.includes("PriorSeventhLowU")&&ps.includes("PriorSeventhLowV")&&ps.includes("Lean.Name.mkNum")&&p.AncestorRaw.body.includes("private theorem low_five_six_zero")&&p.AncestorRaw.body.includes("private theorem low_eleven_thirteen_one"),"Exact existing private-name formulas and signatures retained.");
check("actual_exact_map_aliases",["have hcU0 : carry u L = 0 := hcU","have hcV0 : carry (nextColumns u L) L = 0 := hcV","have hcR0 : carry (nextColumns (nextColumns u L) L) L = 0 := hcR","hParents.1.2.1 6 h6W","simpa only [iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true] using hm"].every(t=>as.includes(t)),"SAME p/L/g/W map and fixed widths.");
check("actual_prior_only_ranges",as.includes("(hAdvance hEleven hG4).2.2.2")&&as.includes("(hOld.2 hEleven hG4)")&&as.includes("hAncestorOld.1.2 hEleven hG4"),"Retained ancestor alternatives, terminal alternatives and old7/2 exclusion provide all conditional ranges.");
const ce=b.Counterexample.body,cea=b.CounterexampleAudit.body,n="omitted_output_bound_counterexample";
const start=ce.indexOf("theorem "+n)+("theorem "+n).length,end=ce.indexOf(" := by decide",start),ceh=ce.slice(start,end);
check("counterexample_closed_full_audit",start>=n.length&&end>start&&ceh===examples(cea)[0]&&arity(ceh)===0,{arity:arity(ceh),proof:"by decide"});
check("counterexample_full_six_row_negation",ce.includes(d16),"The rejected six-row conclusion is copied literally in the closed witness.");
check("no_unproved_source_escape",Object.entries(b).filter(([k])=>!k.includes("Audit")&&!k.includes("Parent")).every(([,v])=>!/(^|\n)\s*(axiom |sorry\b|admit\b)|\b(?:sorry|admit)\b/.test(v.body)),"Text scan only, native gates remain pending.");
const history=input.history;
const scalarInverse=ss.replaceAll("    (hb : b ≤ 18)\n","").replaceAll("hx hy hz hb ha","hx hy hz ha");
const auditInverse=b.ScalarAudit.body.replaceAll("    (hb : b ≤ 18)\n","").replaceAll("hx hy hz hb ha","hx hy hz ha");
const physicalInverse=ps.replace("hX hY hZ (hv.2.2.1 6 h6L) hA hD hAB hBC hCD","hX hY hZ hA hD hAB hBC hCD");
check("missing_bound_exact_inverse",hash(scalarInverse).git_blob==="7185c27a9fdc636c032b050084c3759d5980b470"&&hash(auditInverse).git_blob==="6e3c93dfac7fff0a1b418e1ac55c5ffbc3daac36"&&hash(physicalInverse).git_blob==="c5fc1fd413ea19ee705a1d5bd69e2541e79c9d83",{original_scalar:hash(scalarInverse).git_blob,original_audit:hash(auditInverse).git_blob,original_physical:hash(physicalInverse).git_blob});
const hy=history.actual_hygiene,actualInverse=as.replace(hy.after,hy.before);
check("actual_hygiene_exact_inverse",hash(actualInverse).git_blob===hy.original.git_blob&&header(actualInverse,an)===ah,"Only unused local b/H names receive underscores.");
function rows(s){return [...s.matchAll(/a = (\d+) ∧ b = (\d+) ∧ c = (\d+) ∧ d = (\d+) ∧ x = (\d+) ∧ y = (\d+) ∧ z = (\d+)/g)].map(m=>m.slice(1).map(Number));}
const sevenRows=rows(d7),sixteenRows=rows(d16),generated={seven:[],sixteen:[],oldSixteen:[]};
for(const mode of ["seven","sixteen","oldSixteen"]){
 const vals=mode==="seven"?[5,6,7]:[7,8,9],allowed=mode==="seven"?[2,7,8,9,11,16,17,18]:[2,7,8,11,16,17,18];
 for(const a of vals)for(const x of [0,1])for(const y of [0,1])for(const z of [0,1]){
  const b=2*a+x,c=2*b+1+y-20,d=2*c+z-(mode==="seven"?0:20);
  if(c<0||d<0||!allowed.includes(d)||(mode==="seven"&&d===2)||(mode==="sixteen"&&b>18))continue;
  generated[mode].push([a,b,c,d,x,y,z]);
 }
}
const key=x=>JSON.stringify(x),sorted=x=>x.map(key).sort();
check("new_seven_24_states_exact",key(sorted(generated.seven))===key(sorted(sevenRows))&&sevenRows.length===7,{rows:sevenRows,states:24});
check("new_sixteen_24_states_exact",key(sorted(generated.sixteen))===key(sorted(sixteenRows))&&sixteenRows.length===6,{rows:sixteenRows,states:24});
const counter=[9,19,19,18,1,0,0],extra=generated.oldSixteen.filter(x=>!sorted(sixteenRows).includes(key(x)));
check("original_missing_bound_counterexample",key(extra)===key([counter])&&counter[1]>18,{extra,qualification:"Nonphysical closed arithmetic witness; the original scalar was never native accepted."});
check("sixteen_has_no_output18",sixteenRows.every(x=>x[3]!==18),"Only this new branch-specific consequence, not whole G5=16 exclusion.");
return {schema:"p196.g11-seventh-flat-author-first.v1",checks:result,pass:result.filter(x=>x.pass).length,total:result.length,finite_evidence:generated,native_calls:0,lean_parser_calls:0,accepted_provider_replay:0,source_changes_during_comparison:0};
}

