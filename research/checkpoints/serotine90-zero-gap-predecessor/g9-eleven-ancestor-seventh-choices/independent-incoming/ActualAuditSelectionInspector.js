function inspectG9SixthActualAuditSelection(I,H){
 const B=I.bodies,checks=[];const add=(family,name,pass,evidence)=>checks.push({family,name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const compact=s=>s.replace(/\s+/g," ").trim();
 function unparen(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(!d){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function split(s){s=unparen(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]==="∧"&&d===0)return[unparen(s.slice(0,i)),unparen(s.slice(i+1))];}throw Error("No outer conjunction");}
 function parts(s,needle){const st=s.indexOf(needle);if(st<0)throw Error("missing "+needle);let d=0,c=-1;for(let i=st+needle.length;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===":"&&d===0){c=i;break;}}const e=s.indexOf(" := by",c);if(c<0||e<0)throw Error("declaration");return{header:s.slice(st+needle.length,c),result:s.slice(c+1,e),statement:s.slice(st+needle.length,e)};}
 const examples=s=>Array.from(s.matchAll(/^example\b/gm),m=>parts(s.slice(m.index),"example"));
 function count(s){let n=0;for(let i=0;i<s.length;i++){if(s[i]!=="(")continue;const start=i;let d=1;for(i++;i<s.length&&d;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;}const b=s.slice(start+1,i-1);n+=b.slice(0,b.indexOf(":")).trim().split(/\s+/).length;i--;}return n;}
 function def(s,name){const p=s.indexOf("def "+name),a=s.indexOf(":=",p)+2;if(p<0||a<2)throw Error("def");const rest=s.slice(a),m=/\n(?:(?:private theorem|theorem|def|#print|end)\b|\/--)/.exec(rest);return rest.slice(0,m?m.index:undefined).trim();}
 function expand(s,name,params,body){const re=new RegExp("\\b"+name+"\\b","g");let result="",pos=0,m;while((m=re.exec(s))){result+=s.slice(pos,m.index);let q=m.index+name.length;const args=[];for(let j=0;j<params.length;j++){while(/\s/.test(s[q]))q++;const start=q;if(s[q]==="("){let d=0;do{if(s[q]==="(")d++;else if(s[q]===")")d--;q++;}while(d&&q<s.length);}else{while(q<s.length&&!/\s|[()]/.test(s[q]))q++;}if(q===start)throw Error("argument "+name);args.push(unparen(s.slice(start,q)));}const map=Object.fromEntries(params.map((p,i)=>[p,"("+args[i]+")"]));result+="("+body.replace(new RegExp("\\b("+params.join("|")+")\\b","g"),x=>map[x])+")";pos=q;re.lastIndex=q;}return result+s.slice(pos);}
 const upstream=def(B.upstream,"NineThirteenFourUpstream"),ports=def(B.terminal,"NineFourSixthPorts"),cases=def(B.coupledRaw,"NineThirteenSeventhCases");
 const expUp=s=>expand(s,"NineThirteenFourUpstream",["u","L"],upstream),expPorts=s=>expand(s,"NineFourSixthPorts",["g","N"],ports),expCases=s=>expand(s,"NineThirteenSeventhCases",["a","b","c","g","x","y","z"],cases);


 const range=parts(B.rangeActual,"theorem actual196000_terminal100_nine_thirteen_four_seventh_choices");
 const coupled=parts(B.coupledActual,"theorem actual196000_terminal100_nine_thirteen_four_seventh_profiles");
 const ra=examples(B.rangeActualAudit),ca=examples(B.coupledActualAudit),pa=examples(B.parentAudit);
 add("focused","two_actual_examples_each_and_fourteen_total",ra.length===2&&ca.length===2&&examples(B.rangeRawAudit).length+ra.length+examples(B.coupledRawAudit).length+ca.length===14,{actual_counts:[ra.length,ca.length],total_examples:examples(B.rangeRawAudit).length+ra.length+examples(B.coupledRawAudit).length+ca.length});
 add("range","named_actual_full21_statement_literal",compact(range.statement)===compact(ra[0].statement)&&count(range.header)===21);
 add("range","expanded_actual_full21_header_literal",range.header===ra[1].header);
 add("range","entire_expanded_parent_is_first_conjunct",split(ra[1].result)[0]===unparen(pa[1].result),{characters:unparen(pa[1].result).length});
 add("range","expanded_actual_new_tail_literal",compact(split(range.result)[1])===compact(split(ra[1].result)[1]));
 add("coupled","named_actual_full21_statement_literal",compact(coupled.statement)===compact(ca[0].statement)&&count(coupled.header)===21);
 add("coupled","expanded_actual_full21_header_literal",coupled.header===ca[1].header);
 add("coupled","entire_expanded_range_parent_is_first_conjunct",split(ca[1].result)[0]===unparen(ra[1].result),{characters:unparen(ra[1].result).length});
 add("coupled","full_new_actual_case_expansion_matches_second_example",compact(expCases(split(coupled.result)[1]))===compact(split(ca[1].result)[1]));
 add("focused","second_actual_audits_use_complete_existing_theorem_application",B.rangeActualAudit.slice(B.rangeActualAudit.lastIndexOf(" := by")).includes("T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2")&&B.coupledActualAudit.slice(B.coupledActualAudit.lastIndexOf(" := by")).includes("T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2"));
 return {schema:"p196.incoming-review.g9-sixth-actual-audit-selection-focused.v1",status:checks.every(x=>x.pass)?"PASS_FULL_ACTUAL_AUDIT_COMPARISONS":"FOCUSED_COMPARISON_REQUIRES_REVIEW",input_packet:"64dc78fa2657ca149febdd2d049599a41b449818",original_first:"d7438621c3bb03e156febfe05d5cf78d1dc5d40f",boundary_focus:"357202cf2f465c79f10ebfe24a1e8ad251fe9748",correction:"Actual audit files contain a named example followed by a fully expanded example. The original inspector selected example0 for both roles and hardcoded one example per actual file; this focused inspection selects example1 for expanded comparisons and counts all14 examples.",candidate_edits:0,passed:checks.filter(x=>x.pass).length,total:checks.length,checks,native_calls:0,parser_calls:0,enumeration_calls:0};
}
