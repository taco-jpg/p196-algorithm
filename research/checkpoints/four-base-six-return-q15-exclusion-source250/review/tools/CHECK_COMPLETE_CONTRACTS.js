function reviewSource250Contracts(){
 const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),U=eval("(function(){"+load("root250_type_utilities_raw")+";return {decls,telescope,leanTypeAST,eraseScopedLiteralLets,compact,balanced};})()"),makeStrict=eval("(function(){"+load("root250_strict_type_utilities_raw")+";return makeStrictReview;})()"),source=load("root250_source_raw"),audit=load("root250_audit_raw"),parent=load("root249_source_raw"),cache=load("root797_whole_text_by_git"),checks=[],definitions=[],details=[],seen=new Map();
 const check=(name,pass)=>checks.push({name,pass:!!pass}),get=(body,name)=>{const ds=U.decls(body).filter(d=>d.name===name);if(ds.length!==1)throw Error("Unique declaration:"+name);return ds[0];};
 for(const d of load("root250_prior_definition_templates")){let whole=seen.get(d.whole_source.git_blob_sha1);if(!whole){const body=cache[d.whole_source.git_blob_sha1];if(typeof body!=="string"||H.fingerprint(body).git_blob_sha1!==d.whole_source.git_blob_sha1)throw Error("Imported definition whole source:"+d.name);whole={body,declarations:U.decls(body)};seen.set(d.whole_source.git_blob_sha1,whole);}
  const actual=whole.declarations.find(x=>x.name===d.name);check("exact imported definition:"+d.name,actual&&actual.header===d.header&&actual.body===d.body&&actual.kind==="def");definitions.push({...actual,source_path:d.source_path,whole_source:d.whole_source});}
 for(const d of U.decls(source).filter(d=>d.kind==="def"))definitions.push({...d,source_path:"source/OneEightLow111FourBaseSixFifteenExclusion.lean",whole_source:load("root250_source_pin")});
 const S=makeStrict(U,definitions);
 function unary(n,env={},depth=0){if(n.atom!==undefined)return{atom:env[n.atom]??n.atom};if(n.op==="∀"||n.op==="∃"){const[first,...rest]=n.bind,key="$b"+depth,tail=rest.length?{op:n.op,bind:rest,body:n.body}:n.body;return{op:n.op,bind:[key],body:unary(tail,{...env,[first]:key},depth+1)};}if(n.op==="app")return{op:n.op,head:unary(n.head,env,depth),args:n.args.map(x=>unary(x,env,depth))};if(n.arg)return{op:n.op,arg:unary(n.arg,env,depth)};return{op:n.op,left:unary(n.left,env,depth),right:unary(n.right,env,depth)};}
 const eqN=(a,b)=>JSON.stringify(unary(a))===JSON.stringify(unary(b)),ex=t=>S.expanded(t),eq=(a,b)=>eqN(ex(a).ast,ex(b).ast),args=d=>S.binders(d.header).groups.flatMap(g=>g.names.map(name=>({name,type:g.type,delimiter:g.delimiter})));
 const names=["same_matched_six_eighteen_return_not_fifteen","same_small_low110_four_six_eleven_base_six_fifteen_exclusion"],parents=["same_lower_six_zero_controlled_return","same_small_low110_four_six_eleven_base_seven_controlled_reentry"];
 for(let k=0;k<names.length;k++){const d=get(source,names[k]),lit=get(audit,"literal_"+names[k]),old=get(parent,parents[k]),aa=args(d),bb=args(lit),cc=args(old);
  check(names[k]+": full17 explicit source/literal inputs",aa.length===17&&bb.length===17&&aa.every((x,i)=>x.name===bb[i].name&&x.delimiter==="("&&bb[i].delimiter==="("));
  for(let i=0;i<17;i++){check(names[k]+": entire literal argument type:"+aa[i].name,eq(aa[i].type,bb[i].type));if(k===1||i<16)check(names[k]+": retained phase argument type at position"+i,eq(aa[i].type,cc[i].type));}
  check(names[k]+": complete literal result",eq(S.binders(d.header).result,S.binders(lit.header).result));
  const ast=ex(S.binders(d.header).result).ast;
  check(names[k]+": whole supplied parent/state returned as first conjunct",ast.op==="∧"&&eqN(ast.left,ex(k===0?aa[16].type:S.binders(old.header).result).ast));
  check(names[k]+": literal applies every original argument",U.compact(lit.body)==="by exact "+names[k]+" "+aa.map(x=>x.name).join(" "));
  const residual=[];function walk(n){if(n.atom&&S.templates[n.atom])residual.push(n.atom);if(n.op==="app"){walk(n.head);n.args.forEach(walk);}else if(n.body)walk(n.body);else if(n.arg)walk(n.arg);else if(n.left){walk(n.left);walk(n.right);}}walk(ex(S.binders(lit.header).result).ast);check(names[k]+": no unexpanded project predicates",residual.length===0);
  details.push({name:names[k],arguments:aa.map(x=>x.name),literal_header:H.fingerprint(lit.header),result_ast:H.fingerprint(JSON.stringify(unary(ast))),source_header:d.header,parent_header:old.header});
 }
 const witness=[];
 for(const [current,prior,count]of[["BaseTwoExhaustiveFiniteReturnWithSixExclusion","BaseTwoExhaustiveFiniteReturnWithSevenReentry",2],["LowerFourFirstMatchedExitWithBaseTwoSixExclusion","LowerFourFirstMatchedExitWithBaseTwoSevenReentry",1]]){
  let n=unary(ex(get(source,current).body).ast),p=unary(ex(get(parent,prior).body).ast);
  const bound=[];
  for(let i=0;i<count;i++){check(current+": SAME existential witness"+i,n.op==="∃"&&p.op==="∃"&&JSON.stringify(n.bind)===JSON.stringify(p.bind));bound.push(n.bind);n=n.body;p=p.body;}
  check(current+": whole existing body beneath SAME witnesses",n.op==="∧"&&JSON.stringify(n.left)===JSON.stringify(p));
  witness.push({name:current,prior,bound,retained_body:H.fingerprint(JSON.stringify(n.left)),prior_body:H.fingerprint(JSON.stringify(p)),new_guard:n.right});
 }
 check("generic state exact actual base6 endpoint",eq(args(get(source,names[0]))[16].type,"EighteenMatchedReturnEndpoint P U W L i 6"));
 check("exact local Q8..14 and actual after111 exclusion",eq("SixReturnFifteenExcluded U L i","let T := nextColumns U L\nlet R := nextColumns T L\nlet Q := nextColumns R L\n8≤Q i ∧ Q i≤14 ∧ Q i≠15 ∧ (carry U (L-(i+1))=1 → carry T (L-(i+1))=1 → carry R (L-(i+1))=1 → False)"));
 const noComments=x=>x.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no proof escape tokens or new axioms",![source,audit].some(t=>/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(noComments(t))));
 check("source imports exact current249 module only",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["OneEightLow111FourBaseSevenLowerSixReentry"]));
 check("audit imports exact250 only",JSON.stringify([...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["OneEightLow111FourBaseSixFifteenExclusion"]));
 check("two public theorem source and literal inventory",U.decls(source).filter(d=>d.kind==="theorem"&&!d.private).length===2&&U.decls(audit).filter(d=>d.kind==="theorem"&&!d.private).length===2);
 check("exact source four ordered queries",JSON.stringify([...source.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]))===JSON.stringify(names.flatMap(n=>["#check "+n,"#print axioms "+n])));
 check("exact audit four ordered queries",JSON.stringify([...audit.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]))===JSON.stringify(names.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n])));
 const out={schema:"p196-root797-source250-independent-whole-contracts-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",normalization:{capture_avoiding_definition_expansion:true,alpha:true,grouped_quantifiers_to_unary:true,application_parentheses_only:true,arithmetic_normalization:false,logical_simplification:false},checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),definitions,interfaces:details,witness_preservation:witness,native_execution:0,old_suite_reruns:0};
 store("root250_root_contract_review",out);if(out.failed.length)throw Error("Source250 full contracts:"+out.failed.map(x=>x.name).join("; "));return{total:out.total,passed:out.passed,definitions:definitions.length,full_literals:2,input_types:34};
}
