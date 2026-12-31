function reproduce410(M,D){
 const get=id=>{const b=D[id.git_blob];if(typeof b!=="string")throw Error("missing blob "+id.git_blob);return b;};
 const hs=JSON.parse(get(M.helpers)),h=Object.fromEntries(hs.helpers.map(x=>[x.name,x]));
 const H=Function(h.H.body)(),checked=[];
 const verify=(body,id,label)=>{const got=H.ident(body);if(got.bytes!==id.bytes||got.sha256!==id.sha256||got.git_blob!==id.git_blob)throw Error("identity "+label);checked.push({label,identity:got});return body;};
 verify(get(M.helpers),M.helpers,"helpers");
 for(const x of hs.helpers)verify(x.body,x.identity,"helper "+x.name);
 const I={};
 for(const [k,id]of Object.entries(M.strings))I[k]=verify(get(id),id,k);
 I.OWNERS=Object.fromEntries(Object.entries(M.owners).map(([k,id])=>[k,verify(get(id),id,"owner "+k)]));
 const E=Function(h.E.body+";return {apiDecl,binderArgs};")();
 const R=Function(h.R.body+";return {topBoundary,maskLeanPreservingLength};")();
 const X=Function(h.X.body+";return assertionBlocks;")();
 const F=Function(h.F.body+";return {rightSpineFields,proofTupleNames};")();
 const source=verify(get(M.checker),M.checker,"checker");
 const result=Function(source+";return check410;")()(I,H,E,R,X,F);
 const body=JSON.stringify(result,null,2)+"\n";
 verify(body,M.expected_result,"reproduced result");
 if(body!==verify(get(M.expected_result),M.expected_result,"saved result"))throw Error("result differs");
 return {schema:"p196.392.u18-upstream.saved-reproduction.v1",status:"EXACT_SOURCE_DATA_REPRODUCTION",inputs:H.ident(JSON.stringify(M,null,2)+"\n"),checker:M.checker,helpers:M.helpers,checked,total:result.total,passed:result.passed,failed:result.failed,result_identity:H.ident(body),whole_result_equal:true,execution:{cloud_JS_DATA:true,Lean_parser:0,host:0,native:0,provider:0,enumeration:0,ref:0}};
}
