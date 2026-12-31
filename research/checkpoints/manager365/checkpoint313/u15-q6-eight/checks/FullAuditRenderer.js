"use strict";
function section(declarations) {
  let out="";
  for(const d of declarations) {
    out += [...new Set([...d.opens,"open "+d.namespace])].join("\n")+"\n";
    out += "set_option autoImplicit false\nset_option Elab.async false\n\n";
    if(d.kind==="def") {
      if(d.type!=="Prop")throw new Error("Non-Prop definition requires a typed equality audit: "+d.qualified);
      out += "example "+d.binders+" :\n    "+d.qualified+" "+d.args.join(" ")+" ↔\n    ("+d.body+") := by\n  exact Iff.rfl\n\n";
    } else {
      const prefix=new RegExp("^theorem\\s+"+d.name+"\\b");
      out += d.header.replace(prefix,"example")+" := by\n  exact "+
        d.qualified+" "+d.args.join(" ")+"\n\n";
    }
    out += "#print axioms "+d.qualified+"\n\n";
  }
  return out;
}
function audit(imports,declarations) {
  return imports.map(x=>"import "+x).join("\n")+
    "\n\n/- Full literal type/body requests. SOURCE_ONLY_UNCOMPILED. -/\n"+
    section(declarations);
}
return {section,audit};
