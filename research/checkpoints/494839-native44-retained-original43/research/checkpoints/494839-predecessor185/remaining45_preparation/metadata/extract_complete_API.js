function buildRemaining45API(H, priorApi, ownSource, currentGuard, terminalSource, profileSource, sourceMap) {
  "use strict";
  const need=(b,m)=>{if(!b)throw Error(m);};
  const names=["leftRows","leftRow","clock","advance","cut","norm","leftLow","leftHigh",
    "leftHighDigit","partialRaw","partialEdgeB","headDigit","headDomain",
    "restrictionGuard","targetGuard","extendedGuard","oneGuard"];
  function record(name,kind,module,namespace,path,source,full) {
    const start=source.text.indexOf(full);
    need(start>=0&&source.text.indexOf(full,start+1)===-1,"UNIQUE_DECLARATION:"+name);
    const split=full.indexOf(":=");
    need(split>=0,"SIGNATURE_SEPARATOR:"+name);
    const type=full.slice(0,split),body=full.slice(split+2);
    return {name,kind,private:false,module,namespace,qualified_name:namespace+"."+name,
      source:source.pin,source_file:path,start_byte:H.utf8(source.text.slice(0,start)).length,
      end_byte:H.utf8(source.text.slice(0,start)+full).length,
      full,type,separator:":=",body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
  }
  const called=names.map(name=>{
    const r=JSON.parse(JSON.stringify(priorApi.called.find(x=>x.name===name)));
    need(r&&r.type+r.separator+r.body===r.full,"PRIOR_RECORD:"+name);
    if(name==="oneGuard"){
      const start=currentGuard.text.indexOf(r.full);
      need(start>=0,"CURRENT_ONE_GUARD");
      r.source=currentGuard.pin;
      r.start_byte=H.utf8(currentGuard.text.slice(0,start)).length;
      r.end_byte=r.start_byte+H.utf8(r.full).length;
    }
    return r;
  });
  const tdStart=terminalSource.text.indexOf("def terminalDomain");
  const tdEnd=terminalSource.text.indexOf("\n\nprivate def terminalStepCheck",tdStart);
  need(tdStart>=0&&tdEnd>tdStart,"TERMINAL_DOMAIN_BOUNDARY");
  called.push(record("terminalDomain","def","P196.W20ScalarT240.Terminal53Finite",
    "W20ScalarT240.PrefixWindow45.Terminal53","reference/Terminal53Finite.lean.txt",
    terminalSource,terminalSource.text.slice(tdStart,tdEnd+1)));
  const pwStart=profileSource.text.indexOf("def profileWidth");
  const pwEnd=profileSource.text.indexOf("\n\n",pwStart);
  need(pwStart>=0&&pwEnd>pwStart,"PROFILE_WIDTH_BOUNDARY");
  called.push(record("profileWidth","def","P196.W20ScalarT240.PrefixWindowCaps",
    "W20ScalarT240.PrefixWindow45","reference/PrefixWindowCaps.lean.txt",
    profileSource,profileSource.text.slice(pwStart,pwEnd+1)));
  const module="P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Guards";
  const namespace="W20ScalarT240.Terminal22Selected16ResidualThrough45";
  const own=ownSource.blocks.map(full=>{
    const m=full.match(/^(def|theorem) ([A-Za-z0-9_]+)/);
    need(m,"OWN_HEADER");
    return record(m[2],m[1],module,namespace,
      "source/P196/W20ScalarT240/Terminal22Selected16ResidualThrough45Guards.lean.txt",
      ownSource,full);
  });
  const maps=new Map(sourceMap.map(x=>[x.path,x]));
  for(const r of [...own,...called]){
    const s=maps.get(r.source_file);
    need(s&&s.pin.git_blob===r.source.git_blob,"SOURCE_MAP:"+r.name);
    const utf8=H.utf8(s.text);
    need(H.sha256Bytes(utf8.slice(r.start_byte,r.end_byte))===r.full_pin.sha256,"FULL_BYTE_SPAN:"+r.name);
    need(r.type+r.separator+r.body===r.full,"FULL_RECONSTRUCTION:"+r.name);
    need(H.pin(r.full).git_blob===r.full_pin.git_blob &&
      H.pin(r.type).git_blob===r.type_pin.git_blob &&
      H.pin(r.body).git_blob===r.body_pin.git_blob,"DECLARATION_PINS:"+r.name);
  }
  return {schema:"p196-remaining22-through45-complete-API-v1",
    status:"SOURCE_API_EXTRACTED_NOT_NATIVE_VERIFIED",
    own,called,source_map:sourceMap.map(s=>({path:s.path,module:s.module,...s.pin})),
    qualification:{own_declarations:4,called_declarations:19,axiom_prints:3,
      norm_equation_boundary:"Complete inherited equation branches preserved.",
      current_oneGuard:"Same exact declaration; source span rebound to the reviewed light successor.",
      mathematical_query_invocations:0,native_invocations:0}};
}
