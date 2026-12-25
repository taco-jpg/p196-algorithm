function executeTenRowGapLiteralOnce(hashUtf8) {
  const key="history159_ten_row_gap_literal_extraction01";
  const g=load(key),cp=load("p196_ten_row_gap_literal_consumed_checkpoint_readback");
  if(!g||g.status!=="CONSUMED_BEFORE_BODY"||g.invocations!==0||g.body_started!==false||
      g.prepared_plan_sha256!=="86683b47f555de9d3bebfeced45bb083692e49a99cbb83de08d01d2db6689888"||!cp||cp.exact!==true)
    throw new Error("Exact durable consumed extraction intent required");
  store(key,{...g,status:"RUNNING",invocations:1,body_started:true});
  try {
    const text=load("p196_ten_row_gap_literal_extractor03_text");
    const template=load("p196_ten_row_gap_literal_template01_text");
    const eh=hashUtf8(text),th=hashUtf8(template);
    if(eh.sha256!=="7169af5252d6a7f9c38ecaedff11e36f6063cd41969d034e51ec4e7cb7b701bf"||eh.bytes!==20250||
       th.sha256!=="148aacb9c4d887572b2837a952fdb3569797a77e79b09de7357e1d676ace7cbf"||th.bytes!==21249)
      throw new Error("Exact frozen extractor/template required");
    const pinText=load("p196_ten_row_gap_literal_actual_result_binding_text"),ph=hashUtf8(pinText);
    if(!g.actual_result_binding||ph.sha256!==g.actual_result_binding.sha256||
       ph.bytes!==g.actual_result_binding.bytes)
      throw new Error("Exact actual-result binding required");
    const pin=JSON.parse(pinText),qg=load("history159_ten_row_gap_execution01");
    if(!qg||qg.status!=="RETURNED"||qg.invocations!==1||
       qg.program_sha256!=="3fd7e1e8601e4b0f22bb3d5fac0cda4f9ac436501a88189fac5db368394c787a"||
       qg.result_identity?.sha256!==pin.sha256||qg.result_identity?.bytes!==pin.bytes)
      throw new Error("Original query guard must remain RETURNED1");
    const names=["p196_zero_filter_base_input_text","p196_zero_filter_six_input_text",
      "p196_binary04_actual_result_text","p196_zero_actual_result_text",
      "p196_eighth_actual_result_text","p196_ninth_actual_result_text",
      "p196_tenth_actual_result_text","p196_linked_six_actual_result_text",
      "p196_two_eight_actual_result_text"];
    const raws=names.map(name=>load(name));
    const extract=eval("("+text+")");
    const result=extract(raws,load("p196_ten_row_gap_actual_result_text"),pin,template,hashUtf8);
    store("p196_ten_row_gap_literal_first_result",result);
    const raw=JSON.stringify(result);
    store("p196_ten_row_gap_literal_first_result_text",raw);
    const identity=hashUtf8(raw);
    store("p196_ten_row_gap_literal_first_result_identity",identity);
    if(identity.bytes>33554432)throw new Error("fixed literal result byte bound");
    store(key,{...g,status:"RETURNED",invocations:1,body_started:true,result:identity});
    return identity;
  } catch(error) {
    const failure={name:String(error?.name||"Error"),message:String(error?.message||error)};
    store("p196_ten_row_gap_literal_first_exception",failure);
    store(key,{...g,status:"THREW",invocations:1,body_started:true,first_exception:failure});
    throw error;
  }
}
