return function assembleBound31Source(H,input){
 const need=(x,m)=>{if(!x)throw Error(m);};
 const sorted=v=>Array.isArray(v)?v.map(sorted):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])])):v;
 const equal=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
 const {draftText,currentFinal11Text,mechanismReviewText,helperText,checkerText,selection,records,afterimages}=input;
 need(typeof helperText==="string"&&typeof checkerText==="string","Complete pure authoring helper/checker");
 const bind=new Function(helperText)();
 const result=bind(H,draftText,currentFinal11Text,mechanismReviewText,{selection,records,afterimages});
 const raw=JSON.stringify(result,null,2)+"\n";
 const checked=new Function(checkerText)()(H,raw,draftText);
 need(checked.failed===0,"Whole bound source author checks");
 const pairs={schema:"p196.final11-source-fixtures.draft-to-bound-whole-correspondence.v1",inert_DRAFT:H.pin(draftText),current_bound_SOURCE:selection.bound_Final11_SOURCE,genuine_bound_review:selection.bound_Final11_review,helper:H.pin(helperText),pairs:result.whole_pairs,coordinate_unit:"Sequential current-body UTF16 code units",complete_forward_and_inverse:true,Python:null};
 const pairsText=JSON.stringify(pairs,null,2)+"\n";
 const parts=[];for(let start=0,ordinal=0;start<pairsText.length;ordinal++){
  let end=Math.min(start+1200000,pairsText.length);
  if(end<pairsText.length&&pairsText.charCodeAt(end-1)>=0xD800&&pairsText.charCodeAt(end-1)<=0xDBFF)end--;
  const text=pairsText.slice(start,end),identity=H.pin(text);
  need(identity.bytes<=1250000,"Bounded correspondence part");
  parts.push({path:"correspondence/draft-to-bound.part-"+String(ordinal).padStart(2,"0")+".txt",ordinal,start_utf16:start,end_utf16:end,identity,complete_utf8:text});start=end;
 }
 const correspondenceIndex={schema:"p196.final11-source-fixtures.draft-to-bound-parts.v1",whole_computed_identity:H.pin(pairsText),whole_hosting:"COMPUTED_ONLY_USE_ALL_LISTED_RAW_PARTS",coordinate_unit:"UTF16 code units; complete identities count UTF8 bytes",complete_pairs:pairs.pairs.length,parts:parts.map(({complete_utf8,...x})=>x),reconstruction:"Concatenate every complete raw UTF8 part in ordinal order. No JSON parsing of individual parts. Then hash the whole before parsing.",native:null,controls:null};
 need(parts.map(p=>p.complete_utf8).join("")===pairsText,"Complete whole correspondence reconstruction");
 const summarize={schema:result.schema,status:result.status,input_selection:result.input_selection,source_selection_identity:result.source_selection_identity,bindings:result.bindings,measurements:result.measurements,historical_discovery_outcome:result.historical_discovery_outcome,current_runtime:result.current_runtime,qualification:result.qualification};
 return {result,result_raw:raw,result_identity:H.pin(raw),summary:summarize,author_checks:checked,correspondence_index:correspondenceIndex,correspondence_parts:parts,
  source_leaves:[...result.literal_mechanisms,...result.changed_records],complete_input_identity:{draft:H.pin(draftText),current_Final11:H.pin(currentFinal11Text),mechanism_review:H.pin(mechanismReviewText),helper:H.pin(helperText),checker:H.pin(checkerText)},
  actual_INPUT_or_authority_issued:false,actual_controller:null,actual31:null};
};
