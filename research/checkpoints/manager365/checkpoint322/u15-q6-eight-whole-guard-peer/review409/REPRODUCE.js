function reproduce409(M,D){
 const get=(id)=>{const b=D[id.git_blob];if(typeof b!=="string")throw Error("missing immutable input "+id.git_blob);return b;};
 const helpers=JSON.parse(get(M.helper_bundle)),hc=Object.fromEntries(helpers.helpers.map(h=>[h.name,h]));
 const H=Function(hc.H.body)();
 const checked=[];
 const exact=(b,id,label)=>{const got=H.ident(b);if(got.bytes!==id.bytes||got.sha256!==id.sha256||got.git_blob!==id.git_blob)throw Error("identity "+label);checked.push({label,identity:got});return b;};
 exact(get(M.helper_bundle),M.helper_bundle,"helper bundle");
 for(const h of helpers.helpers)exact(h.body,h.identity,"helper "+h.name);
 const completeBody=exact(get(M.author_complete),M.author_complete,"author complete"),C=JSON.parse(completeBody);
 const receiptBody=exact(get(M.author_receipt),M.author_receipt,"author receipt");
 const records=Object.fromEntries(C.records.map(r=>[r.path,r]));
 for(const r of C.records)exact(r.body,r.identity,"embedded "+r.path);
 const views={};
 for(const v of C.views){
  if(v.operation!=="remove_literal_prefix_suffix")throw Error("unsupported author view");
  const from=records[v.from].body;
  if(!from.startsWith(v.prefix)||!from.endsWith(v.suffix))throw Error("author view delimiters");
  views[v.path]=exact(from.slice(v.prefix.length,from.length-v.suffix.length),v.identity,"author view "+v.path);
 }
 const I={};
 for(const [k,s]of Object.entries(M.inputs)){
  let b;
  if(s.kind==="author_record")b=records[s.path].body;
  else if(s.kind==="author_view")b=views[s.path];
  else if(s.kind==="immutable_blob")b=get(s.identity);
  else throw Error("unsupported input kind");
  I[k]=exact(b,s.identity,"input "+k);
 }
 I.AUTHOR_COMPLETE=completeBody;
 I.AUTHOR_RECEIPT=receiptBody;
 I.EXPECTED_RAW_FIELDS=M.expected_raw_fields;
 I.READBACKS=M.whole_read_records.map(r=>({body:exact(get(r.identity),r.identity,"standalone whole read "+r.path)}));
 I.AUTHOR_REPRODUCTION=JSON.parse(exact(get(M.author_reproduction),M.author_reproduction,"author reproduction"));
 const E=Function(hc.E.body+";return {apiDecl,publicExample,binderArgs,decl};")();
 const R=Function(hc.R.body+";return {topBoundary,maskLeanPreservingLength};")();
 const X=Function(hc.X.body+";return assertionBlocks;")();
 const F=Function(hc.F.body+";return {rightSpineFields,proofTupleNames};")();
 const rawCode=exact(get(M.raw_checker),M.raw_checker,"raw checker"),rawCheck=Function(rawCode+";return checkRaw409;")();
 const code=exact(get(M.checker),M.checker,"independent checker"),check=Function(code+";return check409;")();
 const result=check(I,H,E,R,X,F,rawCheck);
 const resultBody=JSON.stringify(result,null,2)+"\n";
 exact(resultBody,M.expected_result,"reproduced result");
 const saved=exact(get(M.expected_result),M.expected_result,"saved result");
 if(resultBody!==saved)throw Error("result text mismatch");
 return {schema:"p196.392.outer-nine.saved-checker-reproduction.v1",status:"EXACT_REPRODUCTION",manifest_identity:H.ident(JSON.stringify(M,null,2)+"\n"),checker:M.checker,raw_checker:M.raw_checker,helpers:M.helper_bundle,whole_input_identity_checks:checked.length,checked,total:result.total,passed:result.passed,failed:result.failed,result_identity:H.ident(resultBody),exact_saved_result:true,execution:{cloud_JS_DATA:true,Lean_parser:0,host:0,native:0,provider:0,enumeration:0,ref:0}};
}
