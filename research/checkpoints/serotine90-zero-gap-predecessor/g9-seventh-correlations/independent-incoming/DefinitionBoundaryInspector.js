function inspectG9SixthDefinitionBoundary(I,H){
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

 const ca=examples(B.coupledRawAudit);
 const original=I.originalFirst.definitions.cases;
 const doc="\n\n/-- Original terminal reverse constraints remove the intermediate values10..13. -/";
 add("focused","definition_boundary_excludes_only_following_doc_comment",original===cases+doc&&!cases.includes("/--"));
 add("coupled","fully_expanded_five_case_scalar_type",compact(expCases(parts(B.coupledRaw,"theorem flat_seventh_matched_profiles").statement))===compact(ca[4].statement));
 add("coupled","fully_expanded_physical_profile_type",compact(expCases(expUp(parts(B.coupledRaw,"theorem physical_nine_thirteen_four_seventh_profiles").statement)))===compact(ca[6].statement));
 const cp=parts(B.coupledActual,"theorem actual196000_terminal100_nine_thirteen_four_seventh_profiles"),cAa=examples(B.coupledActualAudit)[0];
 add("coupled","full_new_actual_case_expansion_matches",compact(expCases(split(cp.result)[1]))===compact(split(cAa.result)[1]));
 return {schema:"p196.incoming-review.g9-sixth-definition-boundary-focused.v1",status:checks.every(x=>x.pass)?"PASS_FOCUSED_OBSERVER_CORRECTION":"FOCUSED_COMPARISON_REQUIRES_REVIEW",first_result:"d7438621c3bb03e156febfe05d5cf78d1dc5d40f",input_packet:"64dc78fa2657ca149febdd2d049599a41b449818",candidate_edits:0,passed:checks.filter(x=>x.pass).length,total:checks.length,checks,definition:cases,other37checks_replayed:false,native_calls:0,parser_calls:0,enumeration_calls:0};
}
