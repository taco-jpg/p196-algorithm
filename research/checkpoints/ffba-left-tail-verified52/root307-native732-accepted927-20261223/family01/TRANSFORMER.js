(function repairFamily01Source(text) {
  const spans=[];
  const declaration=/^theorem (stemCover_\d+)\b[\s\S]*?(?=\n(?:def |theorem |end |#print)|(?![\s\S]))/gm;
  for (const match of text.matchAll(declaration)) {
    const oldText=match[0].trimEnd();
    const split=oldText.indexOf(" := by\n");
    if(split<0)throw Error("No tactic body: "+match[1]);
    const header=oldText.slice(0,split+" := by\n".length);
    const oldBody=oldText.slice(header.length);
    const hm=/PlainNodeCoverage (\(\[([0-9,]+)\]\+\+tail\)) \[\] (\d+) (\d+) (\d+) (\d+) (\d+)\n      \((stemRows_\d+) outputs\) := by\n$/.exec(header);
    if(!hm)throw Error("Unexpected exact header: "+match[1]);
    const cells=hm[2].split(","), y=cells[0], rest=cells.slice(1).join(",");
    const oldYs="(["+rest+"]++tail)", ys=rest?oldYs:"tail";
    const ports=hm.slice(3,8).join(" "), l=hm[3], i=hm[4], rows=hm[8];
    const cons="("+y+"::"+ys+")";
    let evidence,edgeList=null,oldChildren=null,newBody,kind;
    const nonempty=/^  apply prefix_cons_cover_of_edges (\d+) (\(\[[0-9,]*\]\+\+tail\)) \[\]\n    (\d+) (\d+) (\d+) (\d+) (\d+) (\[[^\n]*\])\n    \(fun row => row∈(stemRows_\d+) outputs\) (\S+)\n([\s\S]*)$/.exec(oldBody);
    if(nonempty){
      if(nonempty[1]!==y||nonempty[2]!==oldYs||nonempty.slice(3,8).join(" ")!==ports||nonempty[9]!==rows)
        throw Error("Nonempty header/call mismatch: "+match[1]);
      kind="typed_children_full_application";
      edgeList=nonempty[8];evidence=nonempty[10];oldChildren=nonempty[11];
      if(!oldChildren.startsWith("  intro edge hEdge\n"))throw Error("Child introduction mismatch");
      newBody="  have hChildren :\n"+
        "      ∀ edge : PrefixTransition, edge∈"+edgeList+" →\n"+
        "        PrefixTransitionCover "+ys+" [] "+l+" "+i+"\n"+
        "          (fun row => row∈"+rows+" outputs) edge := by\n"+
        oldChildren.split("\n").map(line=>"  "+line).join("\n")+"\n";
    }else{
      const empty=/^  exact empty_plain_node_coverage (\d+) (\(\[[0-9,]*\]\+\+tail\)) \[\] (\d+) (\d+) (\d+) (\d+) (\d+) (\S+)$/.exec(oldBody);
      if(!empty||empty[1]!==y||empty[2]!==oldYs||empty.slice(3,8).join(" ")!==ports)
        throw Error("Unexpected empty proof or header mismatch: "+match[1]);
      kind="empty_full_application";evidence=empty[8];newBody="";
    }
    newBody+="  intro result hResult\n"+
      "  have hInput : "+hm[1]+"="+cons+" := rfl\n"+
      "  have hStart : result∈prefixPreimagesWithPorts "+cons+" [] "+ports+" :=\n"+
      "    Eq.mp (congrArg\n"+
      "      (fun word : List Nat => result∈prefixPreimagesWithPorts word [] "+ports+")\n"+
      "      hInput) hResult\n";
    if(kind==="typed_children_full_application"){
      newBody+="  exact prefix_cons_cover_of_edges "+y+" "+ys+" []\n"+
        "    "+ports+" "+edgeList+"\n"+
        "    (fun row => row∈"+rows+" outputs) "+evidence+"\n"+
        "    hChildren result hStart";
    }else{
      newBody+="  exact empty_plain_node_coverage "+y+" "+ys+" [] "+ports+"\n"+
        "    "+evidence+" result hStart";
    }
    spans.push({theorem:match[1],kind,old_offset_utf16:match.index,
      header,old_text:oldText,new_text:header+newBody,old_body:oldBody,new_body:newBody,
      call:{head:y,suffix:ys,source_expression:hm[1],canonical_expression:cons,
        ports:hm.slice(3,8),output:rows,edge_list:edgeList,evidence},
      old_children:oldChildren});
  }
  let output=text;
  for(const s of [...spans].reverse()){
    if(output.slice(s.old_offset_utf16,s.old_offset_utf16+s.old_text.length)!==s.old_text)
      throw Error("Forward span boundary");
    output=output.slice(0,s.old_offset_utf16)+s.new_text+output.slice(s.old_offset_utf16+s.old_text.length);
  }
  let shift=0;
  for(const s of spans){s.new_offset_utf16=s.old_offset_utf16+shift;shift+=s.new_text.length-s.old_text.length;}
  let inverse=output;
  for(const s of [...spans].reverse()){
    if(inverse.slice(s.new_offset_utf16,s.new_offset_utf16+s.new_text.length)!==s.new_text)
      throw Error("Inverse span boundary");
    inverse=inverse.slice(0,s.new_offset_utf16)+s.old_text+inverse.slice(s.new_offset_utf16+s.new_text.length);
  }
  if(inverse!==text)throw Error("Full inverse mismatch");
  return {text:output,spans};
})