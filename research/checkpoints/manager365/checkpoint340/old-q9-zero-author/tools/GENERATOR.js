function generateZeroProfileAudits(P, source, parentFull) {
  const namespace = source.match(/^namespace (.+)$/m)[1];
  const moduleName = "P196." + namespace;
  const own = [...source.matchAll(/^(def|theorem)\s+(\w+)/gm)].map(m => P.apiDecl(source,m[2],"SOURCE"));
  const tail = source.match(/^open .+$/gm).join("\n") + "\nopen " + namespace + "\n\n" +
    own.map(d => P.publicExample(d) + "\n\n#print axioms " + d.qualified + "\n").join("\n");
  const prefix = "import " + moduleName + "\n";
  return {
    public: prefix + "\nset_option autoImplicit false\nset_option Elab.async false\n\n" + tail,
    full: prefix + parentFull + "\n\n" + tail,
    prefix, suffix: "\n\n" + tail
  };
}
