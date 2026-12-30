return function compare(H,completeAuthorReceiptRaw,completeFreshCheckerResultRaw){
const authorPin={bytes:787863,sha256:"5ce636fe86bcbb0774f37c214250dd1e911d72378b8dd4150eb4263a4cf9b929",git_blob:"4bb33ce83149a3429b539eea037b2513c26435ca"};
const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
if(!same(H.pin(completeAuthorReceiptRaw),authorPin))throw Error("complete author receipt identity");
const author=JSON.parse(completeAuthorReceiptRaw),fresh=JSON.parse(completeFreshCheckerResultRaw),reader=author.actual_reader;
if(!reader||reader.fresh_source_readback!==true||reader.fresh_external_whole_reads!==593||reader.received_utf8_bytes!==62674231||reader.original_bodies_stored!==false||reader.original_Actions_requests!==0)throw Error("literal original fresh-reader receipt");
delete author.actual_reader;
if(Object.hasOwn(fresh,"actual_reader"))throw Error("pass the unmodified direct SOURCE checker result; keep new transport receipt separate");
for(const result of [author,fresh]){
if(result.status!=="PASS"||result.source.git_blob!=="10ff30d9d30a9e2717bbd17870cd09b26ef99d95"||result.counts.source_conditions!==4406||result.checks.length!==4406||result.checks.some(x=>x.pass!==true))throw Error("complete successful current SOURCE result");
result.checks.sort((a,b)=>a.id.localeCompare(b.id)||Number(a.pass)-Number(b.pass));
}
const expected=JSON.stringify(author,null,2)+"\n",actual=JSON.stringify(fresh,null,2)+"\n";
if(expected!==actual)throw Error("complete SOURCE result differs beyond parallel check completion order");
return{schema:"p196.fixed4cfd-source-result-comparison.v1",status:"PASS",author_receipt:authorPin,fresh_checker_result:H.pin(completeFreshCheckerResultRaw),canonical_result:H.pin(expected),preserved_condition_count:4406,preserved_condition_multiplicity:true,ignored_only_field:"The author's separately authenticated actual_reader receipt is separated from the direct function return, not asserted for the new caller.",permitted_order_difference:"Only the order of complete checks is normalized. Every condition identifier, duplicate multiplicity, pass value, all other result fields, read identities, counts and the three exact nested output identities must match.",current_native:null,root_adoption:null};
};