(function buildOriginal639Provider(oldSource, cfg) {
  const stages = [];
  let source = oldSource;
  function literal(oldText,newText,expected) {
    const occurrences=source.split(oldText).length-1;
    if(occurrences<1 || (expected!==undefined&&occurrences!==expected))throw Error("Missing/ambiguous provider literal: "+oldText+" "+occurrences);
    const indexes=[];
    let from=0, at;
    while((at=source.indexOf(oldText,from))!==-1){indexes.push(at);from=at+oldText.length;}
    source=source.split(oldText).join(newText);
    const output_indexes=indexes.map((x,i)=>x+i*(newText.length-oldText.length));
    stages.push({kind:"literal",old:oldText,replacement:newText,occurrences,output_indexes});
  }
  function tokens(mapping) {
    const escaped=Object.keys(mapping).sort((a,b)=>b.length-a.length).map(x=>x.replace(/[.*+?^$\{\}()|[\]\\]/g,"\\$&"));
    const re=new RegExp("\\b(?:"+escaped.join("|")+")\\b","g");
    const before=source;
    const counts={};source=source.replace(re,x=>{counts[x]=(counts[x]||0)+1;return mapping[x];});
    const inverse=Object.fromEntries(Object.entries(mapping).map(([a,b])=>[b,a]));
    if(Object.keys(inverse).length!==Object.keys(mapping).length)throw Error("Noninjective provider token map");
    const back=new RegExp("\\b(?:"+Object.keys(inverse).sort((a,b)=>b.length-a.length).join("|")+")\\b","g");
    if(source.replace(back,x=>inverse[x])!==before)throw Error("Provider token inverse differs");
    stages.push({kind:"simultaneous_whole_tokens",mapping,counts});
  }
  if(!/^[a-f0-9]{64}$/.test(cfg.core_sha256)||!/^[a-f0-9]{64}$/.test(cfg.spec_sha256))throw Error("Final core/spec hashes required");
  literal("original637","original639");
  literal("Original637","Original639");
  literal("ORIGINAL637","ORIGINAL639");
  literal("copy637","copy639");
  literal("core654","core655");
  literal("selected320","selected321");
  literal("selected319","selected320");
  literal("SELECTED320","SELECTED321");
  literal("SELECTED319","SELECTED320");
  tokens({"654":"655","653":"654","320":"321","319":"320","640":"642","641":"643","40":"39","242":"239","38":"37","232051416":"234989556","234989556":"237176409","795406134":"797592987","1038377744":"1055085114","17951717523":"17955377833","52046888282":"52059354202","160928504420":"160968527416"});
  literal("50142e1becf93159ca5ab736010ca60b66679d155ec4cd1a7ca396b923064157",cfg.artifact_sha256,1);
  literal("a820bb5f7d9fa9064e355927796a83af46c1946f3fd197bf6a383d7a15ce92bb",cfg.core_sha256,1);
  literal("ac8907cb91de9754e9a3c37fe8791d8ff1e84f33c503ab03ad96677bcba28bb8",cfg.spec_sha256,1);
  literal("c4a0d0640bafc3145042cec4ee9fcca146f5fb92",cfg.head,1);
  literal("p196_native637_whole_ten_exclusion","p196_native639_opening_rows_remaining");
  literal("p196_native637_original636_copy318","p196_native639_original637_copy320");
  literal('"original636": "p196_native639_original637_copy320",\n                "original614": "p196_native637_original614_copy1"',
          '"original637": "p196_native639_original637_copy320"',1);
  literal('"p196_native639_original637_copy320", "p196_native637_original614_copy1"',
          '"p196_native639_original637_copy320"',1);
  literal('catalog["current_tuple_authority"]["accepted_count"] == 654 and\n            set(catalog["providers"]) == {"original636", "original614"} and\n            len(catalog["providers"]["original636"]) == 318 and\n            len(catalog["providers"]["original614"]) == 1,',
          'catalog["current_tuple_authority"] == 654 and\n            set(catalog["providers"]) == {"original637"} and\n            len(catalog["providers"]["original637"]) == 320,',1);
  literal('catalog["providers"]["original636"] + catalog["providers"]["original614"],',
          'catalog["providers"]["original637"],',1);
  literal('[row["id"] for row in plan["providers"]] == ["original636", "original614"] and',
          '[row["id"] for row in plan["providers"]] == ["original637"] and',1);
  literal('plan["paths"]["provider_work_children"]["original636"] + "/" +',
          'plan["paths"]["provider_work_children"]["original637"] + "/" +',1);
  literal('original_runtime["relative"] and\n            "runtime_archive" not in plan["providers"][1],',
          'original_runtime["relative"],',1);
  literal("Original40 plan scope","Original39 plan scope",1);
  literal("Exact original639 merged prior-provider catalog","Exact original639 single prior-provider catalog",1);
  literal("merged319","selected320");
  literal("prior319","prior320");
  literal("and38 unattempted","and37 unattempted");
  literal("Exact320 byte coverage","Exact321 byte coverage",1);
  literal("P196_Original639_52046888282.zip","P196_Original639_52059354202.zip",1);
  let inverse=source;
  for(const stage of stages.slice().reverse()){
    if(stage.kind==="literal"){
      for(const at of stage.output_indexes.slice().reverse()){
        if(inverse.slice(at,at+stage.replacement.length)!==stage.replacement)throw Error("Provider positional inverse mismatch");
        inverse=inverse.slice(0,at)+stage.old+inverse.slice(at+stage.replacement.length);
      }
    }
    else{
      const inv=Object.fromEntries(Object.entries(stage.mapping).map(([a,b])=>[b,a]));
      inverse=inverse.replace(new RegExp("\\b(?:"+Object.keys(inv).sort((a,b)=>b.length-a.length).join("|")+")\\b","g"),x=>inv[x]);
    }
  }
  if(inverse!==oldSource)throw Error("Complete provider inverse failed");
  return {source,stages,inverse_exact:true};
})