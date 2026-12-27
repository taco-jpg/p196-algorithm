function loadIndependentFoundation222OuterSourceInput(manifestWrapper,parts,U){
  const record=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const exact=(w,pin,label)=>{if(!w||typeof w.body!=="string")throw Error("Missing complete "+label);U.assertIdentity(record(w.body),w.record,label+" wrapper");U.assertIdentity(w.record,pin,label);return w.body;};
  if(!manifestWrapper||typeof manifestWrapper.body!=="string")throw Error("Complete manifest wrapper required");
  U.assertIdentity(record(manifestWrapper.body),manifestWrapper.record,"Independent source manifest");
  const m=JSON.parse(manifestWrapper.body);
  if(m.schema!=="p196-independent-foundation222-outer-source-input-manifest-v1"||!Array.isArray(parts)||parts.length!==8||m.source_parts.length!==7)throw Error("Exact eight-part independent source assembly required");
  let text="",next=0;
  for(let i=0;i<7;i++){const p=m.source_parts[i],body=exact(parts[i],p.record,"source part "+i);if(p.index!==i||p.utf16_start!==next||p.utf16_length!==body.length)throw Error("Source text part ordering or extent differs");text+=body;next+=body.length;}
  if(next!==m.source_utf16_length)throw Error("Whole source text extent differs");
  U.assertIdentity(record(text),m.source_input_record,"Whole original source input");
  const supplement=JSON.parse(exact(parts[7],m.supplement_record,"independent supplement"));
  const value={schema:"p196-independent-foundation222-outer-source-input-v1",supplement,author_source_input:JSON.parse(text)};
  const body=JSON.stringify(value,null,2)+"\n";
  const result=record(body);U.assertIdentity(result,m.independent_input_record,"Complete independent source input");
  return{record:result,body,value,part_count:8,assembly_only:true,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0};
}
