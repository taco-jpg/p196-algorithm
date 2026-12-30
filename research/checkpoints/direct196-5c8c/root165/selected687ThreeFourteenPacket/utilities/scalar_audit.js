function buildFullAudit(source,moduleName,namespaceName,theoremName){
 const at=source.indexOf("theorem "+theoremName),proof=source.indexOf(":= by",at);
 if(at<0||proof<0)throw new Error("missing theorem");
 const declaration=source.slice(at,proof).trim();let pos=("theorem "+theoremName).length;const names=[];
 while(pos<declaration.length){while(/\s/.test(declaration[pos]||""))pos++;if(declaration[pos]!=="(")break;let depth=0,end=pos;
  do{if(declaration[end]==="(")depth++;if(declaration[end]===")")depth--;end++;}while(depth>0&&end<declaration.length);
  const binder=declaration.slice(pos+1,end-1);const head=binder.slice(0,binder.indexOf(":")).trim();if(!/^[A-Za-z0-9_\s]+$/.test(head))throw new Error("bad binder "+head);names.push(...head.split(/\s+/));pos=end;
 }
 if(declaration[pos]!==":")throw new Error("unexpected conclusion");
 const example=declaration.replace("theorem "+theoremName,"example");
 return {full:"import "+moduleName+"\nset_option autoImplicit false\nset_option Elab.async false\n\n"+example+" :=\n  "+namespaceName+"."+theoremName+"\n    "+names.join(" ")+"\n",imported:"import "+moduleName+"\n#print axioms "+namespaceName+"."+theoremName+"\n",contract:{module:moduleName,theorem:namespaceName+"."+theoremName,argument_count:names.length,argument_names:names,literal_declaration:declaration}};
}
return buildFullAudit;