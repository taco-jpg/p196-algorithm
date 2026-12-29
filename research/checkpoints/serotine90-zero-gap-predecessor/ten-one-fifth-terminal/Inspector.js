function inspectG4OneAttachment(input, hash) {
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

const un = function un(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;};
const and = function and(s){s=un(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i),s.slice(i+1)];}throw Error("No top conjunction")};
const exists = function exists(s){s=un(s);const m=/^∃ a K e J b H,/.exec(s);if(!m)throw Error("six witness");return s.slice(m[0].length)};

const lambdaApps=function lambdaApps(s,name,n,binders,body){let out="",pos=0;for(;;){let i=s.indexOf(name,pos);if(i<0)return out+s.slice(pos);out+=s.slice(pos,i);let at=i+name.length,args=[];for(let j=0;j<n;j++){while(/\s/.test(s[at]))at++;const start=at;if(s[at]==="("){let depth=0;do{if(s[at]==="(")depth++;if(s[at]===")")depth--;at++;}while(depth>0&&at<s.length);}else while(at<s.length&&/[A-Za-z0-9_'.]/.test(s[at]))at++;if(start===at)throw Error("missing argument");args.push(s.slice(start,at));}out+="((fun "+binders+" =>\n  "+body+") "+args.join(" ")+")";pos=at;}};
const definition=(s,n)=>{const k=s.indexOf("def "+n);if(k<0||!/\s/.test(s[k+4+n.length]))throw Error("missing "+n);const b=s.indexOf(":=",k)+2,tail=s.slice(b),m=tail.match(/\n(?:private\s+)?(?:theorem|def)\s|\n\/--|\n#print|\nend /);return tail.slice(0,m?m.index:tail.length).trim();};
const b=input.bodies,checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
const norm=s=>s.replace(/\s+/g,"");
for(const[k,v]of Object.entries(b)){const got=hash(v),p=input.pins[k];ck("whole_input_"+k,got.git_blob===p.git_blob&&got.sha256===p.sha256&&got.bytes===p.bytes,{pin:got.git_blob,bytes:got.bytes});}
const expand=s=>{for(const[n,v]of Object.entries(input.definitions))s=lambdaApps(s,n,v.arity,v.binders,v.body);return s;};
const pn=["physical_ten_one_terminal_fifth","physical_ten_one_matched_fifth"],pa=examples(b.PhysicalAudit);
ck("four_physical_examples",pa.length===4,{examples:pa.length});
for(let i=0;i<2;i++){
 const h=header(b.Physical,pn[i]);
 ck("named_"+pn[i],h===pa[i]&&arity(h)===12,{arity:arity(h)});
 ck("expanded_"+pn[i],norm(expand(h))===norm(pa[i+2]),"Complete inputs and results expanded; connective and parentheses preserved.");
}
const an="actual196000_terminal100_ten_one_fifth",ah=header(b.Actual,an),a=split(ah),ae=examples(b.ActualAudit);
ck("original23_header",a.params===split(header(b.Parent,"actual196000_terminal100_ten_bad_fifth_excluded")).params&&arity(ah)===23,"Original23 inputs byte-identical.");
ck("two_actual_examples",ae.length===2,{examples:ae.length});
ck("named_actual_type",ah===ae[0],"Entire named actual header/result literal.");
const a0=and(a.result),a1=and(a0[1]);
ck("whole_old23_source_result",un(a0[0])===un(input.old_named_results.parent23),{characters:input.old_named_results.parent23.trim().length});
ck("whole_old21_source_result",un(a1[0])===un(input.old_named_results.parent21),{characters:input.old_named_results.parent21.trim().length});
const ea=split(ae[1]),e0=and(ea.result),e1=and(e0[1]);
ck("expanded_actual_header",ea.params===a.params,"All original23 hypotheses retained.");
ck("whole_old23_expanded",un(e0[0])===un(input.old_expanded_results.parent23),{characters:input.old_expanded_results.parent23.trim().length});
ck("whole_old21_expanded",un(e1[0])===un(input.old_expanded_results.parent21),{characters:input.old_expanded_results.parent21.trim().length});
ck("expanded_new_actual_conclusion",norm(un(e1[1]))===norm(un(input.expanded_addition))&&norm(un(e1[1]))===norm(un(expand(a1[1]))),"Both new physical predicates expanded on the SAME supplied p/g rows.");
const md=definition(b.Physical,"TenOneMatchedFifth"),m0=and(md);
const oldRange=split(header(b.Range,"physical_ten_one_sixth_range")).result;
ck("whole_upstream_range_retained",un(m0[0])===un(oldRange),"All12 old range conjuncts, including the full TenElevenFifthResult and balance, retained.");
const td=definition(b.Physical,"TenOneTerminalFifth");
let terminalTail=td.slice(td.indexOf("TenOrdinaryFourth g N"));
for(let j=0;j<14;j++)terminalTail=and(terminalTail)[1];
ck("terminal_last_field_exact",un(terminalTail)==="OneTerminalFifthCases (g 5) (e 5)","Actual hPorts uses exactly14 right projections.");
ck("same_terminal_widths",td.includes("carry e ((N + 1) - 5) = 0")&&td.includes("carry e ((N + 1) - 6)")&&td.includes("carry b ((N + 1) - 6)"),"E/B reflected indices use their widthN+1.");
ck("original_terminal_equations_retained",td.includes("e 5 = g 5 % 10 + 1 + (g 5 + carry g (N - 6)) / 10")&&td.includes("b 5 = e 5 % 10 + (e 5 + carry e ((N + 1) - 6)) % 10")&&td.includes("d 5 = b 5 % 10 + (b 5 + carry b ((N + 1) - 6)) % 10"),"Original growing/flat/flat equations are literal result fields.");
ck("old_public_suppliers_used",b.Physical.includes("physical_ten_ordinary_fourth g N hg hN5")&&b.Physical.includes("physical_ten_one_sixth_range u L hu hL")&&b.Physical.includes("one_fifth_matched_cases"),"No generic inverse or previous arithmetic provider proof is reconstructed.");
ck("typed_local_carry_aliases",b.Actual.includes("have hcU0 : carry u L = 0 := hcU")&&b.Actual.includes("have hcV0 : carry v L = 0 := hcV")&&b.Actual.includes("have hcR0 : carry r L = 0 := hcR"),"Concrete previously measured alias issue avoided.");
ck("complete_upstream_map_transport",b.Actual.includes("have hMapG5 : nextColumns r L 5 = columnSum g W 5")&&b.Actual.includes("hPrevious.1.1.1.2.1 5 h5W")&&b.Actual.includes("hMapG5 hCases"),"One actual G5 coefficient is transported from the full old U-to-G iterPairs map.");
ck("both_complete_terminal_map_transports",b.Actual.includes("hPrevious.2.1.2.2.1 4 h4Z")&&b.Actual.includes("hPrevious.2.1.2.2.1 5 h5Z")&&b.Actual.includes("hIterD"),"D4 and D5 are from the original terminal map, not new witnesses.");
ck("all_low_is_derived",b.Actual.includes("hBase.2.2.2.1")&&b.Actual.includes("exact hAllLow 4 h4Z")&&b.Actual.includes("exact hAllLow 5 h5Z")&&!/hD[45]\s*:/.test(a.params),"No new low-column premise.");
ck("no_new_age_or_width_premise",a.params===split(header(b.Parent,"actual196000_terminal100_ten_bad_fifth_excluded")).params&&b.Actual.includes("have hL10 : 10 ≤ L := hRefined.2.1.2.2.2"),"Width comes from the same retained original21 ancestor witness.");
ck("public_proofs_have_no_omega",! /\bomega\b/.test(b.Physical.slice(b.Physical.indexOf("theorem physical_ten_one_terminal_fifth")))&&! /\bomega\b/.test(b.Actual.slice(b.Actual.indexOf("theorem "+an))),"All new arithmetic automation is isolated in small private Nat helpers.");
ck("all_three_axiom_commands",pn.every(n=>b.PhysicalAudit.includes("#print axioms P196.Direct196Nongrowth.TerminalTenOneFifthPhysical."+n))&&b.ActualAudit.includes("#print axioms P196.Direct196Nongrowth.Earlier000Terminal100TenOneFifth."+an),"Commands only; no native axiom result claimed.");
ck("no_unproved_escape",![b.Physical,b.PhysicalAudit,b.Actual,b.ActualAudit].some(s=>/(?:\bsorry\b|\badmit\b|^axiom\s|native_decide)/m.test(s)),"No proof placeholder or unverified axiom introduced.");
return {schema:"p196.g10-one-terminal-attachment-author-first.v1",status:"SOURCE_ONLY_AUTHOR_COMPARISON",checks,pass:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,lean_parser_calls:0,new_enumeration_calls:0,provider_replays:0,provider_edits:0,ref_mutations:0};
}
