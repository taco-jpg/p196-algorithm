(function generateCollector(baselinePublisher,baselineWorkflow,cfg,G){
  function edit(text,id,oldText,newText,expected){
    const offsets=[];for(let i=text.indexOf(oldText);i>=0;i=text.indexOf(oldText,i+oldText.length))offsets.push(i);
    if(!oldText||oldText===newText||offsets.length!==expected)throw Error("exact edit "+id+" count "+offsets.length);
    const beforePin=G.textPin(text),regions=offsets.map((offset,k)=>({before_offset_utf16:offset,after_offset_utf16:offset+k*(newText.length-oldText.length),before:oldText,after:newText}));
    const out=text.split(oldText).join(newText);
    return {text:out,group:{id,before_pin:beforePin,after_pin:G.textPin(out),occurrences:expected,regions}};
  }
  function apply(text,changes){const groups=[];for(const [id,a,b,n]of changes){const x=edit(text,id,a,b,n);text=x.text;groups.push(x.group);}return{text,groups};}
  const oldExpected='EXPECTED = {\n    17974826623: (136492, "37a3ab89f2c6bf51ea3aefed795cf9810c74f354677317fe3329099b024788ee", "original_metadata"),\n    17974961121: (450, "2a92b21ed2e565263c2cb3e1eebb8bcbd13fb274ba54158caf2d690a786cec4f", "original_upload_receipt"),\n}';
  const newExpected="EXPECTED = {\n"+cfg.selected.map(a=>'    '+a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}";
  const publisher=apply(baselinePublisher,[
    ["description","failed Core624 intake diagnostic metadata","failed Sixth-on-Carry624 intake diagnostic metadata",1],
    ["collector_slug","e8-core624-intake-first-diagnostic-collector01","e8-sixth-carry624-intake-first-diagnostic-collector01",3],
    ["producer_run","ORIGINAL_RUN = 52101028488","ORIGINAL_RUN = "+cfg.producer.run,1],
    ["producer_job","ORIGINAL_JOB = 161101735997","ORIGINAL_JOB = "+cfg.producer.job,1],
    ["producer_head",'ORIGINAL_HEAD = "2e8a76c1fbe8f78ab026641f4395c1ef9f189969"','ORIGINAL_HEAD = "'+cfg.producer.head+'"',1],
    ["selected_small_originals",oldExpected,newExpected,1],
    ["output_prefix","reports/research/EightCore624IntakeFailureMetadata01/52101028488",cfg.output_prefix,1],
    ["producer_slug","e8-core02-after-crop623-intake01","e8-sixth-after-carry624-intake01",2],
    ["explicit_receipt_first_order","for aid in sorted(EXPECTED):","for aid in (18017381244, 18016951464):",1]
  ]);
  const p=G.textPin(publisher.text);
  const workflow=apply(baselineWorkflow,[
    ["description","Core624 intake diagnostic metadata","Sixth-on-Carry624 intake diagnostic metadata",1],
    ["collector_slug","e8-core624-intake-first-diagnostic-collector01","e8-sixth-carry624-intake-first-diagnostic-collector01",7],
    ["controls_directory","e8_core624_intake_first_diagnostic_collector01_v1","e8_sixth_carry624_intake_first_diagnostic_collector01_v1",4],
    ["publisher_length","p.stat().st_size == 15152","p.stat().st_size == "+p.bytes,1],
    ["publisher_digest","2978c9dfa9cc37c9ba3b986ebe60c00e8bf4cc7222d4e359f3cd4e904845f654",p.sha256,1]
  ]);
  return{publisher:publisher.text,workflow:workflow.text,inverse:{schema:"p196.e8.sixth-failed-intake-metadata-collector.exact-inverses.v1",publisher:{baseline:G.textPin(baselinePublisher),current:p,groups:publisher.groups},workflow:{baseline:G.textPin(baselineWorkflow),current:G.textPin(workflow.text),groups:workflow.groups},disclosed_algorithm_delta:{component:"main archive selection header",old:"for aid in sorted(EXPECTED):",current:"for aid in (18017381244, 18016951464):",reason:"Receipt artifact ID exceeds data ID; root requires receipt first. The complete loop body is byte-identical.",other_algorithm_changes:[]}}};
})
