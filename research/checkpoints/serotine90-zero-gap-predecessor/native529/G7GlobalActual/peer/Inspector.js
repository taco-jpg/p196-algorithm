function inspect(I,H){
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

const B=I.bodies,d=JSON.parse(B.delta.body),r=JSON.parse(B.failure.body),o=B.original.body,n=B.selected.body;
const checks=[],add=(id,pass,detail)=>checks.push({id,pass:Boolean(pass),detail}),count=(s,x)=>s.split(x).length-1;
const name="actual196000_terminal100_seven_global_fifth",oh=header(o,name),nh=header(n,name);
add("complete_input_identities",Object.values(B).every(x=>{const h=H(x.body);return h.git_blob===x.identity.git_blob&&h.bytes===x.identity.bytes&&h.sha256===x.identity.sha256;}),Object.keys(B));
add("unique_exact_patch",count(o,d.before)===1&&count(n,d.after)===1,{before:d.before,after:d.after});
add("forward_exact",o.replace(d.before,d.after)===n,{bytes_delta:H(n).bytes-H(o).bytes});
add("inverse_exact",n.replace(d.after,d.before)===o,"No other source byte changed.");
add("complete_public23_type_literal",oh===nh&&arity(nh)===23,{characters:nh.length,arity:arity(nh)});
add("imports_and_options_literal",o.split("\n").filter(s=>/^(import |set_option )/.test(s)).join("\n")===n.split("\n").filter(s=>/^(import |set_option )/.test(s)).join("\n"),"No import, proof budget or option change.");
add("original_audit_binding",r.audit.identity.git_blob===B.audit.identity.git_blob&&d.unchanged_full_audit.git_blob===B.audit.identity.git_blob,"7d491ab3 unchanged.");
add("failed_original_compile_only",r.status==="FAILED_OR_INTERRUPTED"&&r.stages.length===1&&r.stages[0].stage==="compile"&&r.stages[0].timeout===true&&r.stages[0].log.identity.bytes===0&&r.source.identity.git_blob===B.original.identity.git_blob,"210.141s empty-log timeout; phase/cause not located.");
add("explicit_original_arithmetic_goal",nh.includes("(hT : 8 ≤ T)")&&d.after==="hlater T (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 8) hT)\n      (by decide : 0 < 3)) (Nat.le_refl T) d Z hd","0<8<=T gives0<T; Nat.sub_lt with0<3 givesT-3<T.");
add("no_new_placeholders_or_axioms",!/(^|\s)(sorry|admit|axiom|unsafe)\b/m.test(n)&&!d.after.includes("omega"),"Only the proof of the existing hlater age argument changes.");
return{schema:"p196.g7-global-explicit-age.focused-peer-first.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,parser_calls:0};}
