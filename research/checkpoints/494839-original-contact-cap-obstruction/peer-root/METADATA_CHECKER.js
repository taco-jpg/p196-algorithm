function checkContactMetadata(x,H){
const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});
for(const doc of x.inverse.documents){
 for(const side of ["before","after"])ck("whole inverse "+doc.name+" "+side,H.equal(H.textPin(doc[side].whole_utf8),doc[side].pin));
}
const doc=x.inverse.documents.find(d=>d.name==="API"),before=JSON.parse(doc.before.whole_utf8),after=JSON.parse(doc.after.whole_utf8);
ck("inverse current API literal",doc.after.whole_utf8===x.apiRaw);
for(const key of ["subject","whole_source_utf8","own_declarations","public_types","public_type_order","ordered_audits","complete_public_type_driver","public_type_document","direct_imports","whole_addition_inverse"])ck("unchanged mathematical API "+key,H.equal(before[key],after[key]));
ck("complete contract text binding unchanged",H.equal(before.direct_defining_contracts.document,after.direct_defining_contracts.document));
for(const f of x.addition.files){
 ck("new file absent before "+f.path,f.before===null);
 ck("new file whole bytes "+f.path,H.equal(H.textPin(f.after.whole_utf8),f.after.pin));
 ck("new file exact subject "+f.path,f.after.whole_utf8===x.source||f.after.whole_utf8===x.driver);
}
return checks;}