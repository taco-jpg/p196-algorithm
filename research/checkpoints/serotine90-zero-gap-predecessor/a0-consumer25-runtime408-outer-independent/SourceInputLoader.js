function loadA0Consumer25OuterIndependentInput(manifestWrapper,construction,supplement,U){
 const auth=(w,expected,label)=>{if(!w||typeof w.body!=="string")throw Error(label+" missing whole source");const id=U.rawIdentity(U.utf8Encode(w.body,33554432));U.assertIdentity(id,w.record,label);if(expected)U.assertIdentity(id,expected,label);return id;};
 auth(manifestWrapper,null,"independent source manifest");const m=JSON.parse(manifestWrapper.body);
 if(m.schema!=="p196-a0-consumer25-outer-independent-input-manifest-v1")throw Error("manifest schema");
 auth(construction,m.components.construction,"whole reversible construction");auth(supplement,m.components.supplement,"independent source supplement");
 const value={schema:"p196-a0-consumer25-outer-independent-source-input-v1",construction,supplement};
 const body=JSON.stringify(value,null,2)+"\n",record=U.rawIdentity(U.utf8Encode(body,33554432));U.assertIdentity(record,m.assembled_input,"complete source assembly");
 return{value,body,record,assembly_only:true,actual_reader_invocations:0,decoder_invocations:0};
}
