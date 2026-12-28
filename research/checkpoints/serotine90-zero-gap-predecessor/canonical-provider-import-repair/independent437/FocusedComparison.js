function checkCanonicalProviderDelta437(I,U,P,AP){
 const O=[],C=(id,f,topic)=>{try{O.push({id,status:f()?"PASS":"FAIL",topic});}catch(e){O.push({id,status:"ERROR",topic,error:String(e)});}};
 const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const ident=(body,record)=>eq(U.rawIdentity(U.utf8Encode(body,33554432)),record),valid=w=>ident(w.body,w.record),N=s=>s.replace(/\s+/g,"");
 const S=JSON.parse(I.subject.body),F=JSON.parse(I.first.body),E=I.expected;
 C("01",()=>["subject","first","author_index","author_review","author_checks","manual","parser","audit_parser","utility"].every(k=>valid(I[k])),"Whole independent direct-input/evidence identities.");
 C("02",()=>S.pairs.length===4&&JSON.stringify(S.pairs.map(x=>x.name))===JSON.stringify(E.pairs.map(x=>x.name)),"Exactly the four authorized source pairs.");
 for(let i=0;i<4;i++){
  const x=S.pairs[i],f=F.pairs[i],e=E.pairs[i],tag=String(i+1);
  C("pair"+tag+"-identities",()=>ident(x.old_body,x.old_source)&&ident(x.new_body,x.new_source)&&ident(x.audit_body,x.audit)&&x.old_source.computed_git_blob===e.old&&x.new_source.computed_git_blob===e.new&&x.audit.computed_git_blob===e.audit,"Complete old/new source and unchanged audit: "+x.name);
  C("pair"+tag+"-first-freeze",()=>x.old_body===f.old_body&&x.new_body===f.new_body&&x.audit_body===f.audit_body,"Final selection remains the first frozen four-pair correction.");
  C("pair"+tag+"-span",()=>x.span.start===0&&x.span.from===E.old_import&&x.span.to===E.new_import&&x.old_body.startsWith(E.old_import)&&x.new_body.startsWith(E.new_import),"One exact first-line import replacement.");
  C("pair"+tag+"-inverse",()=>E.new_import+x.old_body.slice(E.old_import.length)===x.new_body&&E.old_import+x.new_body.slice(E.new_import.length)===x.old_body,"Whole forward and reverse substitution.");
  C("pair"+tag+"-unchanged-tail",()=>x.old_body.slice(E.old_import.length)===x.new_body.slice(E.new_import.length),"Every namespace, declaration, table, proof, option and query byte after the import is unchanged.");
  C("pair"+tag+"-declarations",()=>JSON.stringify([...x.new_body.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]))===JSON.stringify(e.publics)&&e.publics.every((name,k)=>{const a=P(x.old_body,name),b=P(x.new_body,name);return a.declaration===b.declaration&&b.args.length===e.arities[k];}),"Exact unchanged public declarations and arities.");
  C("pair"+tag+"-audit",()=>{const a=AP(x.audit_body);return a.length===e.publics.length&&x.audit_body.startsWith("import P196.Direct196Nongrowth."+x.name+"\n")&&a.every((z,k)=>{const d=P(x.new_body,e.publics[k]);return z.header===d.header&&N(z.result)===N(d.result)&&N(z.proof)===N(e.publics[k]+" "+d.args.join(" "));});},"Unchanged audit module interface and complete direct applications.");
 }
 C("03",()=>S.provider.module===E.provider_module&&S.provider.record.computed_git_blob===E.provider_source&&valid(S.provider)&&S.provider.body.startsWith("import Std\n"),"Canonical provider identity and existing Std import.");
 const lines=S.provider.body.split("\n"),stack=[],scopes=[];
 for(let i=0;i<lines.length;i++){const line=lines[i].trim();let m;if(m=/^namespace\s+([\w.]+)$/.exec(line))stack.push({kind:"namespace",name:m[1]});else if(m=/^section(?:\s+([\w.]+))?$/.exec(line))stack.push({kind:"section",name:m[1]??""});else if(m=/^end(?:\s+([\w.]+))?$/.exec(line)){if(m[1]){const at=stack.map(x=>x.name).lastIndexOf(m[1]);if(at>=0)stack.length=at;else stack.pop();}else stack.pop();}scopes[i]=stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");}
 C("04",()=>E.provider_symbols.length===15&&E.provider_symbols.every(x=>scopes[x.line-1]===x.namespace&&lines.slice(x.line-1,x.line+8).join("\n")===x.excerpt),"All15 needed provider declarations have their exact lexical namespaces and source anchors.");
 C("05",()=>S.history.length===8&&S.history.every(valid),"Eight complete prior author/peer indexes remain authenticated history.");
 C("06",()=>S.diagnostic.seq===14310&&S.diagnostic.actor==="agent:365"&&JSON.stringify(S.diagnostic)===JSON.stringify(F.diagnostic_event)&&S.diagnostic.payload.text.includes(E.provider_module),"The genuine held module-name diagnostic is preserved.");
 const result=JSON.parse(I.author_checks.body),review=JSON.parse(I.author_review.body);
 C("07",()=>result.total===39&&result.passed===39&&result.failed===0&&result.invocations===1&&review.count===39&&review.failed===0,"Author focused39 receipt is bound, not replayed.");
 C("08",()=>JSON.parse(I.manual.body).topics.length===9&&JSON.parse(I.manual.body).disclosure.includes("Did not author")&&S.preparation.includes("cache"),"Focused manual disclosure and actual preparation history are retained.");
 C("09",()=>I.operations.mathematical_or_numeric_replay===0&&I.operations.author_or_ancestor_replay===0&&I.operations.native===0&&I.operations.provider_object_acquisition===0,"No mathematical/numeric/author/native replay or object relabeling/acquisition.");
 const failures=O.filter(x=>x.status!=="PASS");
 return{schema:"p196.canonical-provider-import-delta.independent437-checks.v1",status:failures.length?"FAIL_FOCUSED_DELTA":"PASS_FOCUSED_DELTA",observations:O,total:O.length,pass:O.length-failures.length,fail:failures.length,failures,scope:I.scope,selected:E.pairs,qualification:"Four source import deltas and provider API visibility only; no new mathematical review or native acceptance."};
}
