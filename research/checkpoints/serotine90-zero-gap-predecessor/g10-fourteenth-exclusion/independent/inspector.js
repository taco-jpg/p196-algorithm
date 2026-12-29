function inspectG10Fourteen(input, sources, hash) {
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

const un = function un(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;};
const and = function and(s){s=un(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i),s.slice(i+1)];}throw Error("No top conjunction")};
const exists = function exists(s){s=un(s);const m=/^∃ a K e J b H,/.exec(s);if(!m)throw Error("six witness");return s.slice(m[0].length)};

const lambdaApps=function lambdaApps(s,name,n,binders,body){let out="",pos=0;for(;;){let i=s.indexOf(name,pos);if(i<0)return out+s.slice(pos);out+=s.slice(pos,i);let at=i+name.length,args=[];for(let j=0;j<n;j++){while(/\s/.test(s[at]))at++;const start=at;if(s[at]==="("){let depth=0;do{if(s[at]==="(")depth++;if(s[at]===")")depth--;at++;}while(depth>0&&at<s.length);}else while(at<s.length&&/[A-Za-z0-9_'.]/.test(s[at]))at++;if(start===at)throw Error("missing argument");args.push(s.slice(start,at));}out+="((fun "+binders+" =>\n  "+body+") "+args.join(" ")+")";pos=at;}};
const norm=s=>s.replace(/\s+/g,""),checks=[];
const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
const b=input.bodies;
for(const [k,v] of Object.entries(b)){const expected=input.pins[k],got=hash(v);ck("exact_archived_"+k,got.git_blob===(expected.git_blob||expected.computed_git_blob)&&got.bytes===expected.bytes&&got.sha256===expected.sha256,{pin:got.git_blob,bytes:got.bytes});}
for(let i=0;i<3;i++){ck("independent_source_"+i,sources["source"+i].body===b[["raw","terminal","actual"][i]],sources["source"+i].identity);ck("independent_audit_"+i,sources["audit"+i].body===b[["rawAudit","terminalAudit","actualAudit"][i]],sources["audit"+i].identity);}
const rn=["ten_fourteen_fifth_ports","zero_zero_sixth_nines","physical_ten_fourteen_fifth_ports","physical_ten_fourteen_sixth_nines"],ra=examples(b.rawAudit),rc=[13,14,6,9];
ck("raw_six_audit_examples",ra.length===6,{count:ra.length});
for(let i=0;i<4;i++){const h=header(b.raw,rn[i]);ck("full_raw_"+rn[i],h===ra[i]&&arity(h)===rc[i],{arity:arity(h)});}
const fd=def(b.ranges,"TenElevenFifthResult");
ck("existing_fifth_definition_exact",fd===b.fifthDefinition,"Independent extraction of the actual provider definition.");
for(let i=2;i<4;i++){const h=split(header(b.raw,rn[i])),e=split(ra[i+2]),expected=lambdaApps(h.result,"TenElevenFifthResult",4,"(u : Nat → Nat) (L g3 g4 : Nat)",fd);ck("full_expanded_raw_"+rn[i],h.params===e.params&&norm(expected)===norm(e.result),"All old physical fields and new result compared; only whitespace normalized.");}
const tn=["twelve_thirteen_low_fifth_ports","low_one_zero_small_seventh_impossible","physical_ten_fourteen_sixth_terminal_impossible"],ta=examples(b.terminalAudit),tc=[11,11,13];
ck("three_terminal_full_examples",ta.length===3,{count:ta.length});
for(let i=0;i<3;i++){const h=header(b.terminal,tn[i]);ck("full_terminal_"+tn[i],h===ta[i]&&arity(h)===tc[i],{arity:arity(h)});}
ck("terminal_audit_namespace_scope",/^open DecimalDigits FoldedDecimal(?: NormalizationBridge)?$/m.test(b.terminalAudit),{original_blocker:"Admissible and nextColumns are defined in FoldedDecimal; carry in DecimalDigits. The original physical audit example has neither namespace opened. Imported source opens are not audit scope."});
const ah=header(b.actual,"actual196000_terminal100_ten_fourteen_excluded"),oh=header(b.parent,"actual196000_terminal100_ten_bad_fifth_excluded"),A=split(ah),O=split(oh),aa=examples(b.actualAudit),oa=examples(b.parentAudit);
ck("original23_inputs_literal",arity(ah)===23&&A.params===O.params,{arity:arity(ah)});
ck("single_full_expanded_actual_audit",aa.length===1&&split(aa[0]).params===A.params,"One complete expanded example, not an abbreviated theorem check.");
ck("entire_old_named_result",un(and(A.result)[0])===O.result.trim(),{trimmed_characters:O.result.trim().length});
ck("entire_old_expanded_result",un(and(split(aa[0]).result)[0])===split(oa[0]).result.trim(),{trimmed_characters:split(oa[0]).result.trim().length});
ck("exact_new_exclusion_tail",un(and(A.result)[1])===un(and(split(aa[0]).result)[1])&&un(and(A.result)[1])==="columnSum g W 3 = 10 → columnSum g W 4 ≠ 14","Only the conditional G4=14 exclusion is appended.");
function project(s,path){for(const n of path)s=and(s)[n-1];return un(s);}
const base=project(O.result,[1,1,1,1,1]);
ck("exact_existing_all_low_projection",project(base,[2,2,2,1])==="∀ i, i < Z → columnSum d Z i ≤ 9","Actual uses hBase.2.2.2.1, inherited from the genuine global parent.");
ck("exact_existing_terminal_projection",project(base,[2,1]).startsWith("PriorFourthContract T L W Z p g d ∧"),"hTerminal.1.1 is the retained TerminalThirdNineContract.");
ck("same_original_witness_and_lower",b.actual.includes("obtain ⟨a, K, e, J, ancestorB, H, hSame, hGrow⟩ := hStrong.2")&&b.actual.includes("hHistory hSelected.2.1 hK6 hFifth.2.1")&&b.actual.includes("hP hLower.2.2"),"Existing eleven-ancestor lower is applied to the same Q/U and U4=11; no new inverse.");
ck("same_actual_modes_and_maps",["have hcU0 : carry u L = 0 := hcU","have hcV0 : carry v L = 0 := hcV","have hcR0 : carry r L = 0 := hcR","hPrevious.1.1.1.2.1 5 h5W","hPrevious.2.1.2.2.1 5 h5Z","hPrevious.2.1.2.2.1 6 h6Z","hFlags.2.1"].every(t=>b.actual.includes(t)),"Both three-step maps, original widths and later nongrowth flags retained.");
ck("no_new_actual_low_column_premises",!A.params.includes("hD5")&&!A.params.includes("hD6")&&!A.params.includes("hLower"),"D5/D6 low and the ancestor lower are derived from the original23 inputs.");
ck("existing_lower_public_api",header(b.lower,"physical_eleven_ancestor_sixth_lower").includes("7 ≤ u 5"),"Existing full11 supplier and completed peer6ed8 reused.");
ck("existing_ordinary_public_api",header(b.ordinary,"physical_ten_ordinary_fourth").includes("TenOrdinaryFourth g N"),"Existing full8 supplier and completed parent peer0b33 reused.");
ck("terminal_exact_active_indices",b.terminal.includes("(folded_carry_transition e (N + 1) 6 h6E")&&b.terminal.includes("folded_delay_update g N 5 h5N")&&b.terminal.includes("((N + 1) - 7)"),"Raw widthN≥7 supplies all original6 and output-widthN+1 indices.");
ck("all_eight_axiom_commands",rn.every(n=>b.raw.includes("#print axioms "+n))&&tn.every(n=>b.terminal.includes("#print axioms "+n))&&b.actual.includes("#print axioms actual196000_terminal100_ten_fourteen_excluded"),"Commands only; no native axiom result claimed.");
ck("no_unproved_proof_escape",[b.raw,b.terminal,b.actual].every(s=>!/(^|\n)\s*(axiom |sorry\b|admit\b)|\b(?:sorry|admit)\b/.test(s)),"Text scan, not kernel verification.");
return {schema:"p196.g10-fourteen-independent-first.v1",status:"ORIGINAL_SELECTION_STATIC_REVIEW",checks,pass:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,lean_parser_calls:0,enumeration_calls:0,source_edits:0};
}

