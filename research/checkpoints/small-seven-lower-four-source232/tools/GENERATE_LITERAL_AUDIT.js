function buildSmallSevenLiteralAudit(files, makeParser) {
  const p = makeParser();
  const source = files["draft/OneEightLow111SmallSevenLowerFour.lean"];
  for (const definition of JSON.parse(files["LITERAL_DEFINITIONS.json"])) p.define(definition.name, definition.full);
  function render(node){
   if(node.k==="atom")return node.v;
   if(node.k==="bound")return "_bound"+node.id;
   if(node.k==="not")return "(¬ "+render(node.body)+")";
   if(node.k==="app")return "("+render(node.f)+" "+render(node.arg)+")";
   if(node.k==="op")return "("+render(node.left)+" "+node.op+" "+render(node.right)+")";
   if(node.k==="quant")return "("+node.q+" "+node.ids.map(id=>"_bound"+id).join(" ")+", "+render(node.body)+")";
   throw Error("Unknown normalized AST kind "+node.k);
  }
  const names = ["same_small_seven_low011_lower_four","same_small_low110_seven_reduction"];
  let out = "import OneEightLow111SmallSevenLowerFour\n\nnamespace P196.Research.OneEightLow111SmallSevenLowerFourAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.OneEightLow111SmallSevenLowerFour\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n";
  for (const name of names) {
    const sig = p.signature(source, name, "theorem");
    const parameters = sig.groups.flatMap(group => group.names.map(name => ({name, type:group.type})));
    out += "theorem literal_" + name + "\n";
    out += parameters.map(parameter => "    (" + parameter.name + " : " + render(p.normalized(parameter.type)) + ")").join("\n");
    out += " :\n    " + render(p.normalized(sig.result)) + " := by\n  exact " + name + " " + parameters.map(parameter => parameter.name).join(" ") + "\n\n";
    out += "#check literal_" + name + "\n#print axioms literal_" + name + "\n\n";
  }
  return out + "end P196.Research.OneEightLow111SmallSevenLowerFourAudit\n";
}
