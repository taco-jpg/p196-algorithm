
function norm(s){return String(s).replace(/\s+/g," ").trim();}
function need(condition,message){if(!condition)throw Error(message);}
function uncomment(s){
 let out="",depth=0,line=false,str=false,esc=false;
 for(let i=0;i<s.length;i++){
  const a=s[i],b=s[i+1];
  if(line){if(a==="\n"){line=false;out+="\n";}continue;}
  if(depth){if(a==="/"&&b==="-"){depth++;i++;}else if(a==="-"&&b==="/"){depth--;i++;}else if(a==="\n")out+="\n";continue;}
  if(str){out+=" ";if(esc)esc=false;else if(a==="\\")esc=true;else if(a==='"')str=false;continue;}
  if(a==="-"&&b==="-"){line=true;i++;out+=" ";continue;}
  if(a==="/"&&b==="-"){depth=1;i++;out+=" ";continue;}
  if(a==='"'){str=true;out+=" ";continue;}
  out+=a;
 }
 need(depth===0&&!str,"unterminated comment/string in selected source");
 return out;
}
function balanced(s){
 const pairs={")":"(","]":"[","}":"{","⟩":"⟨"},stack=[];
 for(const c of uncomment(s)){
  if("([{⟨".includes(c))stack.push(c);
  else if(Object.prototype.hasOwnProperty.call(pairs,c))need(stack.pop()===pairs[c],"mismatched delimiter "+c);
 }
 need(stack.length===0,"unclosed delimiters");
 return true;
}
function allContains(body,parts,label){
 for(const part of parts)need(norm(body).includes(norm(part)),label+": missing "+part);
}
function sameIdentity(U,body,record,label){
 const actual=U.rawIdentity(U.utf8Encode(body,33554432));
 U.assertIdentity(actual,record,label);
 return actual;
}
function countOccurrences(body,part){return body.split(part).length-1;}


function compareM2244AffineRepair433(P,U){
 const observations=[];
 const get=r=>{const o=P.pool[P.roles[r]];need(o&&typeof o.body==="string","missing role "+r);return o.body;};
 const group=(name,f)=>{try{const details=f();observations.push({name,status:"PASS",details});}catch(e){observations.push({name,status:"FAIL",error:String(e.message||e)});}};
 const D=Function(get("declaration_parser")+";return parseDH16Declaration;")();
 const old=get("original_source"),s=get("source"),a=get("audit"),inv=JSON.parse(get("complete_text_inverse"));
 group("Exact complete five-stage text delta and inverse",()=>{
   for(const [sha,o] of Object.entries(P.pool)){sameIdentity(U,o.body,o.record,sha);need(o.record.computed_git_blob===sha,"pool key");}
   sameIdentity(U,P.prior_complete_input.body,P.prior_complete_input.record,"prior input");
   need(Object.keys(P.pool).length===P.direct_bodies&&P.prior_input_containers===1&&P.whole_input_containers===P.direct_bodies+1,"explicit input counts");
   need(inv.original.body===old&&inv.selected.body===s&&inv.unchanged_audit.body===a,"whole text inverse bodies");
   let forward=old;
   for(const [i,c]of inv.ordered_changes.entries()){
     if(c.deleted===""){need(i===0&&countOccurrences(forward,c.anchor)===1,"unique insertion anchor");forward=forward.replace(c.anchor,c.inserted+c.anchor);}
     else {need(forward.includes(c.deleted),"missing ordered old span "+c.id);forward=forward.replace(c.deleted,c.inserted);}
   }
   need(forward===s,"forward literal equality");
   let reverse=s;
   for(const c of [...inv.ordered_changes].reverse()){need(countOccurrences(reverse,c.inserted)===1,"unique selected span "+c.id);reverse=reverse.replace(c.inserted,c.deleted);}
   need(reverse===old,"reverse literal equality");
   need(inv.ordered_changes.length===5&&inv.counts.helper_declarations===4&&inv.counts.call_substitutions===4,"delta counts");
   return {text_stages:5,new_private_declarations:4,call_substitutions:4,complete_source_audit_bodies:3};
 });
 group("Four bounded affine statements and unchanged caller conclusions",()=>{
   const specs=[
    ["affine_two_after_eleven","(x c b : Nat) (h : 2 + 10 * (c + 1) = x + 11 + 1 + b)","10 * c = x + b","affine_two_after_eleven (q 1) (carry q 2) (backCarry q N 1) hEq1"],
    ["affine_four_after_four","(x c b : Nat) (h : 4 + 10 * (c + 0) = x + 4 + 0 + b)","10 * c = x + b","affine_four_after_four (q 3) (carry q 4) (backCarry q N 3) hEq3"],
    ["affine_four_after_thirteen","(x c b : Nat) (h : 4 + 10 * (c + 1) = x + 13 + 1 + b)","10 * c = x + b","affine_four_after_thirteen (q 3) (carry q 4) (backCarry q N 3) hEq3"],
    ["affine_nine_tail","(u x c : Nat) (h : u + 10 * (c + 1) = x + 9 + 1 + 1)","u + 10 * (c + 1) = x + 11","affine_nine_tail (nextColumns q N 4) (q 4) (carry q 5) hEq4"]
   ];
   for(const [name,header,result,call]of specs){const d=D(s,name);need(norm(d.header)===norm(header)&&norm(d.result)===norm(result),"new scalar contract "+name);need(norm(d.proof)==="by omega","small pure Nat omega "+name);need(countOccurrences(s,call)===1,"one exact new call "+name);}
   for(const n of ["growing_third_profile","growing_fourth_profile","growing_high_impossible"]){need(D(old,n).type===D(s,n).type,"changed private caller type "+n);}
   const manual=JSON.parse(get("manual"));need(manual.scalar_assessments.length===4&&manual.scalar_assessments.every(x=>x.Nat_values===3),"manual affine assessment count");
   return {new_affine_statements:4,max_Nat_values:3,exact_calls:4,private_caller_types_preserved:3};
 });
 group("All public and unaffected declaration bytes preserved",()=>{
   const oldNames=[...old.matchAll(/^(?:private )?theorem (\w+)/gm)].map(x=>x[1]);
   const newNames=[...s.matchAll(/^(?:private )?theorem (\w+)/gm)].map(x=>x[1]);
   const added=newNames.filter(x=>!oldNames.includes(x));
   need(added.join("|")==="affine_two_after_eleven|affine_four_after_four|affine_four_after_thirteen|affine_nine_tail","only four new declarations");
   const changed=new Set(["growing_third_profile","growing_fourth_profile","growing_high_impossible"]);
   for(const n of oldNames)if(!changed.has(n))need(D(old,n).declaration===D(s,n).declaration,"unaffected declaration "+n);
   const pubs=["m_two_two_four_four_high_profile","m_two_two_four_four_high_parents"];
   for(const [i,n]of pubs.entries()){need(D(old,n).declaration===D(s,n).declaration,"complete public declaration "+n);need(D(s,n).args.length===[5,12][i],"public arity");}
   const summary=JSON.parse(get("native_owner_inverse"));
   need(summary.audit.git_blob===P.roles.audit&&summary.public_count===2&&summary.audit_identical===true,"native owner public/audit record");
   need(inv.unchanged_audit.record.computed_git_blob===P.roles.audit,"unchanged full audit identity");
   need(old.split("\n").filter(x=>x.startsWith("import ")).join("\n")===s.split("\n").filter(x=>x.startsWith("import ")).join("\n"),"imports");
   balanced(s);balanced(a);
   need(!/\b(sorry|admit|native_decide)\b/.test(uncomment(s)),"no proof hole/new native tactic");
   return {complete_public_declarations:2,interfaces:[5,12],audit:"literal unchanged",new_imports:0};
 });
 group("Observed failure and qualified prior review retained without replay",()=>{
   const f=JSON.parse(get("original_native_failure")),out=get("original_native_stdout");
   need(f.status==="FAILED_COMPILE"&&f.selected.source.git_blob===P.roles.original_source,"actual original compile status");
   need(f.stages.length===1&&f.stages[0].exit_code===1&&f.stages[0].stdout.git_blob===P.roles.original_native_stdout,"exact failure stdout");
   need(countOccurrences(out,"error: omega could not prove the goal:")===4&&out.includes("sorryAx"),"four original errors and failed audit output retained");
   const idx=JSON.parse(get("original_peer_index")),rev=JSON.parse(get("original_peer_review"));
   need(idx.selected.source.computed_git_blob===P.roles.original_source&&rev.selected.source.computed_git_blob===P.roles.original_source,"old peer selection");
   need(P.no_execution.original_comparison===0&&P.no_execution.native===0&&P.no_execution.scalar_assignments===0,"no replay scope");
   need(P.current_native_qualification.includes("No final selected native RESULT"),"pending native qualification");
   return {old_native_failure:"preserved",original_elapsed_seconds:f.active_seconds,original_source_peer:"reused without replay",selected_final_native_receipt:"not held at freeze"};
 });
 return {schema:"p196-independent433-M2244-affine-repair-checks-v1",observations,total:observations.length,passed:observations.filter(x=>x.status==="PASS").length,failed:observations.filter(x=>x.status==="FAIL"),source_execution:0,scalar_assignments:0,old_comparison_replay:0,native:0};
}
