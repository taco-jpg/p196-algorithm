function checkTerminalPackage(input,H) {
 const A=Function(input.helpers+";return {balanced,topAssign,topColon,binderArgs,combine};")();
 const checks=[],add=(id,pass,details)=>checks.push({id,pass:!!pass,...(details===undefined?{}:{details})});
 const id=x=>H.ident(x);
 const eqId=(x,y)=>x.bytes===y.bytes&&x.sha256===y.sha256&&x.git_blob===y.git_blob;
 const parse=x=>JSON.parse(x.body);
 function checkRec(label,r){add(label+".identity",eqId(id(r.body),r.identity));}
 for(const [key,value] of Object.entries(input))if(value&&typeof value.body==="string"&&value.identity)checkRec(key,value);
 for(const [key,value] of Object.entries(input.originals))checkRec("original."+key,value);
 for(const [key,value] of Object.entries(input.owners))checkRec("owner."+key,value);
 const source=input.selected_source.body,api=parse(input.api),inverse=parse(input.inverse);
 const olds=input.originals;
 function replaceOnce(text,old,neu,label){add(label+".unique",text.split(old).length===2);return text.replace(old,neu);}
 function forward(text,spans,label){for(let i=0;i<spans.length;i++)text=replaceOnce(text,spans[i].old,spans[i].new,label+"."+i);return text;}
 function backward(text,spans,label){for(let i=spans.length-1;i>=0;i--)text=replaceOnce(text,spans[i].new,spans[i].old,label+"."+i);return text;}
 const d=inverse.first_public_extension.span;
 const first=olds.partial.body.slice(0,d.offset)+d.new+olds.partial.body.slice(d.offset+d.old.length);
 add("partial_to_first",first===olds.first.body);
 add("first_to_partial",first.slice(0,d.offset)+d.old+first.slice(d.offset+d.new.length)===olds.partial.body);
 const n=inverse.source_name_correction;
 const paired=replaceOnce(first,n.old,n.replacement,"name_fix");
 add("name_fix.forward",paired===olds.paired.body);
 add("name_fix.inverse",replaceOnce(paired,n.replacement,n.old,"name_inverse")===first);
 const num=forward(paired,inverse.canonical_lift.spans,"numeric");
 add("numeric.forward",num===olds.numeric.body);
 add("numeric.inverse",backward(num,inverse.canonical_lift.spans,"numeric_inverse")===paired);
 const final=forward(num,inverse.literal_digit_prefixes.spans,"digits");
 add("digits.forward",final===source);
 add("digits.inverse",backward(final,inverse.literal_digit_prefixes.spans,"digits_inverse")===num);
 const as=inverse.audit_scope_correction.span;
 add("audit_scope.public_forward",replaceOnce(olds.old_public_audit.body,as.old,as.new,"audit_public")===input.public_audit.body);
 add("audit_scope.extra_forward",replaceOnce(olds.old_extra_audit.body,as.old,as.new,"audit_extra")===input.extra_audit.body);
 add("audit_scope.public_inverse",replaceOnce(input.public_audit.body,as.new,as.old,"audit_public_inverse")===olds.old_public_audit.body);
 add("audit_scope.extra_inverse",replaceOnce(input.extra_audit.body,as.new,as.old,"audit_extra_inverse")===olds.old_extra_audit.body);
 add("audit_scope.full_reconstruct",A.combine([input.parent_full.body,input.extra_audit.body,input.public_audit.body])===input.full_audit.body);
 function blocks(s){const starts=[...s.matchAll(/^example\b/gm)].map(m=>m.index);return starts.map((p,i)=>{let b=s.slice(p,starts[i+1]??s.length);const e=/\n(?:#print\b|open\b|set_option\b|namespace\b|end\b)/.exec(b);return(e?b.slice(0,e.index):b).trim();});}
 const all=blocks(input.full_audit.body),old=blocks(input.parent_full.body);
 add("full216",all.length===216);add("parent198",old.length===198);
 for(let i=0;i<old.length;i++)add("parent_literal."+i,all[i]===old[i]);
 let binders=0;
 for(let i=0;i<all.length;i++){
  const pos=A.topAssign(all[i]),header=all[i].slice(0,pos).trim(),rest=header.replace(/^example\b/,"").trim(),c=A.topColon(rest),b=rest.slice(0,c).trim(),args=A.binderArgs(b);
  binders+=args.length;
  add("full_header."+i,header===api.all_complete_assertions[i].header&&JSON.stringify(args)===JSON.stringify(api.all_complete_assertions[i].args));
 }
 add("full1534",binders===1534);
 const queries=[...input.full_audit.body.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 add("queries216",queries.length===216&&JSON.stringify(queries)===JSON.stringify(api.axiom_queries));
 for(const d of api.full_public){
  add("public_decl."+d.name,source.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
  add("public_full_example."+d.name,input.public_audit.body.includes(d.full_audit_assertion));
  add("public_arity."+d.name,A.binderArgs(d.binders).length===d.arity);
 }
 for(const d of api.additional_owner_spans){
  const own=input.owners[d.owner.git_blob];
  add("owner_literal."+d.qualified,!!own&&own.body.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
  add("owner_full_example."+d.qualified,input.extra_audit.body.includes(d.full_audit_assertion));
  add("owner_arity."+d.qualified,A.binderArgs(d.binders).length===d.arity);
 }
 for(const d of api.private_declarations)add("private_literal."+d.name,source.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
 for(const [name,d] of Object.entries(input.private_copies))add("private_copy."+name,source.includes(d.body));
 const imports=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 add("imports",JSON.stringify(imports)===JSON.stringify(["P196.Direct196Nongrowth.TwoEntryActualTenShortReturn","P196.Direct196Nongrowth.TwoEntryTenKFiveCarryCore","P196.Agent124ForwardInvariant.A124W3Final"]));
 add("options",JSON.stringify(source.match(/^set_option .+$/gm))===JSON.stringify(["set_option autoImplicit false","set_option Elab.async false"]));
 add("no_placeholder",!/^axiom\b|\bsorry\b|\badmit\b|\bnative_decide\b/m.test(source));
 add("source_balanced",A.balanced(source));add("audit_balanced",A.balanced(input.full_audit.body));
 for(const [name,row] of Object.entries(input.control.rows)){
  const lit="([ "+row.join(", ")+" ] : List Nat).getD i 0";
  add("literal_row_twice."+name,source.split(lit).length===3);
 }
 const numeric=Function(input.fixed_data_checker+";return checkTerminalPhysical;")()(input.control.rows,input.control.steps);
 add("independent_data_exact",JSON.stringify(numeric)===JSON.stringify(parse(input.data)));
 add("independent_data3032",numeric.passed===3032&&numeric.total===3032&&numeric.failed.length===0);
 const lookup=parse(input.fwd);
 for(const [name,x] of Object.entries(lookup.rows)){
  const pre=input.control.rows[name].slice(0,3),key=pre.reduce((n,d)=>19*n+d,1);
  add("fwd."+name,JSON.stringify(pre)===JSON.stringify(x.prefix)&&key===x.key&&x.result.some===0);
 }
 const sourcePublic=[...source.matchAll(/^(?:def|theorem) (\w+)/gm)].map(x=>x[1]);
 add("public_three",JSON.stringify(sourcePublic)===JSON.stringify(["CanonicalPhysicalHistory","TerminalPhysicalFrame","complete_k5_terminal_control"]));
 add("canonical_seed_unidentified",source.includes("Canonical (orbit n 9)")&&!source.includes("Canonical (orbit 196"));
 add("true_terminal_explicit",source.includes("FirstGReturn 58 g 8 57")&&source.includes("RetainedPostReturn 57 58 q h p g 8 57"));
 add("all_fwd_retained",Object.keys(lookup.rows).length===10);
 return {schema:"KFiveTerminalPhysicalPackageChecksV1",status:checks.every(x=>x.pass)?"PASS_DATA_SOURCE_TEXT_ONLY":"FINDINGS",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),data_subchecks:numeric.total,native:0};
}
