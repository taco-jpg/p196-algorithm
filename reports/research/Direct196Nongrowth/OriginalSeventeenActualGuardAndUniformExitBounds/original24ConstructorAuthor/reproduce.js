function reproduce(get) {
  const buildInput=JSON.parse(get("1abbc69693a0a36ce898d3a57bbd558ab9a7b8d7"));
  const build=new Function(get("2d05a4cb75b2bcfc4ae01ca935cd5c2306daad1a")+";return build;")();
  const out=build(buildInput);
  if(out.source!==get("adb71f8d0b2a477c09aa786748cd811b855900d1"))throw Error("source bytes");
  if(out.audit!==get("f55fdae091e92d43f83e6b338f0df8d1bb3bb67c"))throw Error("audit bytes");
  const verify=new Function(get("0aae8bd97047ea2237e98a564c788e44ddf7f846")+";return verify;")();
  const report=verify(JSON.parse(get("9ba5283e2b79cb8086d5edaf4b0c2003da4a35b9")));
  if(JSON.stringify(report,null,2)+"\n"!==get("9e515387ae3ada12871a377501f31d39399e9fe6"))throw Error("author report bytes");
  return {source:out.source,audit:out.audit,report};
}