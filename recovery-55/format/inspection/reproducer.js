return function(H,T,SOURCEraw,externalByExactRole={},mode="check"){
 const source=JSON.parse(SOURCEraw),R={},external=[];
 if(source.schema!=="p196.current-row-format-inspection.source.v1")throw Error("Exact SOURCE schema");
 for(const record of source.records){
  if(Object.prototype.hasOwnProperty.call(R,record.role))throw Error("Duplicate role");
  let raw;
  if(record.delivery==="inline-complete-utf8")raw=record.complete_utf8;
  else if(record.delivery==="literal-role-reuse")raw=R[record.reuse_role];
  else if(record.delivery==="exact-external-utf8"){raw=externalByExactRole[record.role];external.push(record.role);}
  else throw Error("Unknown delivery");
  if(typeof raw!=="string"||JSON.stringify(H.pin(raw))!==JSON.stringify(record.identity))throw Error("Whole role identity: "+record.role);
  R[record.role]=raw;
 }
 if(JSON.stringify(Object.keys(externalByExactRole).sort())!==JSON.stringify(external.sort()))throw Error("Exact external role domain");
 const checker=R[source.checker.role];
 if(JSON.stringify(H.pin(checker))!==JSON.stringify(source.checker.identity))throw Error("Whole source checker");
 const result=new Function(checker)()(H,T,R,mode);
 const expected=mode==="check"?source.expected_result:mode==="constructor"?source.expected_constructor_result:mode==="pairs"?source.expected_pairs:null;
 if(expected&&JSON.stringify(H.pin(result))!==JSON.stringify(expected))throw Error("Exact reproduced result");
 return result;
};