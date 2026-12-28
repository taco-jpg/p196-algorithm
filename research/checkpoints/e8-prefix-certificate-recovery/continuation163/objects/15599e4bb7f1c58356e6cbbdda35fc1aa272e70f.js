(function declarations(text){
  const starts=[...text.matchAll(/^(?:(private|protected|noncomputable) )?(def|theorem|lemma|macro|structure|abbrev)\s+(?:"([^"]+)"|([A-Za-z_][A-Za-z0-9_'.]*))/gm)];
  const commands=[...text.matchAll(/^(?:namespace|end|open|set_option|#print|import|(?:private |protected |noncomputable )?(?:def|theorem|lemma|macro|structure|abbrev))\b/gm)].map(m=>m.index);
  return starts.map(m=>{
    const start=m.index,end=commands.find(p=>p>start)??text.length,body=text.slice(start,end);
    let marker;
    if(m[2]==="macro")marker=body.indexOf("=>")+2;
    else if(m[2]==="structure")marker=body.indexOf("where")+5;
    else { const assign=body.indexOf(":="); const equation=body.search(/\n[ \t]*\|/); marker=assign>=0&&(equation<0||assign<equation)?assign+2:equation>=0?equation:1; }
    if(marker<2||marker>body.length)throw Error("Missing complete declaration header: "+(m[3]||m[4]));
    const header=body.slice(0,marker);
    return{name:m[3]||m[4],kind:m[2],private:m[1]==="private",start_utf16:start,end_utf16:end,
      header_start_utf16:start,header_end_utf16:start+marker,text:body,header};
  });
})
