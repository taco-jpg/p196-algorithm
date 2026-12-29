function inspectRootG4OneTerminal(source, audit, research, closed, hash) {
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

const un = function un(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;};
const and = function and(s){s=un(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i),s.slice(i+1)];}throw Error("No top conjunction")};
const exists = function exists(s){s=un(s);const m=/^∃ a K e J b H,/.exec(s);if(!m)throw Error("six witness");return s.slice(m[0].length)};

const norm=s=>s.replace(/\s+/g,"");
const checks=[], ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
ck("exact_source",hash(source).git_blob==="354b5cda7c65e6af203b589ad45e316e9da1b09c",hash(source));
ck("exact_audit",hash(audit).git_blob==="60c5324db3a861e8e08eeeac679b7f63b88a1387",hash(audit));
ck("research_source_binding",research.source.git_blob===hash(source).git_blob&&research.source.bytes===hash(source).bytes,"Original research status remains SOURCE_ONLY_UNCOMPILED.");
const names=["one_fourth_terminal_ports","one_fifth_terminal_cases","one_fifth_matched_cases"],counts=[9,16,17], es=examples(audit);
ck("exact_five_audit_examples",es.length===5,{count:es.length});
for(let i=0;i<3;i++){const h=header(source,names[i]);ck("full_"+names[i],h===es[i]&&arity(h)===counts[i],{arity:arity(h)});}
const p1=split(header(source,names[1])),p2=split(header(source,names[2]));
const e1=split(es[3]),e2=split(es[4]);
const d1=def(source,"OneTerminalFifthCases"),d2=def(source,"OneMatchedFifthCases");
ck("literal_terminal_expansion",p1.params===e1.params&&norm(un(e1.result))===norm(d1),"Full16 inputs retained and exact11-disjunct result expanded.");
ck("literal_matched_expansion",p2.params===e2.params&&norm(un(e2.result))===norm(d2),"Full17 inputs retained and exact11-disjunct result expanded.");
ck("single_std_source_import",source.match(/^import .+$/gm)?.join("\n")==="import Std","No project provider import or reconstruction.");
ck("audit_only_candidate_import",audit.match(/^import .+$/gm)?.join("\n")==="import P196.Direct196Nongrowth.TerminalTenOneFifthScalar","Imported candidate is the only audit source import.");
ck("namespace_scope",audit.includes("open P196.Direct196Nongrowth.TerminalTenOneFifthScalar"),"Both public predicates and all three endpoints share the opened namespace; remaining types/functions are Nat/Std.");
ck("source_options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 400000"),"Existing option values preserved.");
ck("all_three_axiom_commands",names.every(n=>audit.includes("#print axioms P196.Direct196Nongrowth.TerminalTenOneFifthScalar."+n)),"Commands only, no axiom-gate result claimed.");
ck("explicit_terminal_numeric_bound",p1.params.includes("(hg : g ≤ 18)")&&p1.params.includes("(hz : z ≤ 1)")&&p1.params.includes("(hx : x ≤ 1)")&&p1.params.includes("(hy : y ≤ 1)"),"No unstated upper bound is used for g or the three bits.");
ck("explicit_matched_input_bounds",p2.params.includes("(hu9 : 9 ≤ u)")&&p2.params.includes("(hu11 : u ≤ 11)")&&["x","y","z"].every(v=>p2.params.includes("h"+v+" : "+v+" ≤ 1")),"All scalar search ranges are genuine hypotheses.");
ck("exact_terminal_pairs_closed_check",closed.checks.terminal_pairs_exact&&closed.terminal_pairs.length===11,"Finite evidence agrees with the complete source predicate, not just a subset.");
ck("exact_matched_rows_closed_check",closed.checks.all_eleven_matched_rows_exact&&closed.matched_rows.length===11,"All stated inward bits remain correlated with SAME u,v,r,g.");
ck("no_physical_or_actual_claim",source.includes("The physical wrapper must derive all ordinary/reverse carry equations")&&research.mathematics.conditional_only===true,"Physical premise derivation and actual23 attachment remain separate obligations.");
ck("no_unproved_escape",!/(?:\bsorry\b|\badmit\b|^axiom\s|native_decide)/m.test(source+"\n"+audit),"Text scan only, not kernel verification.");
return {schema:"p196.root-g4-one-terminal-independent-first.v1",status:"SOURCE_API_REVIEW_ONLY",checks,pass:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,lean_parser_calls:0,provider_replays:0,source_edits:0,closed_scalar_enumeration:"Separate finite evidence only; no native proof substitution."};
}
