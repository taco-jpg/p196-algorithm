function declaration(s,name,kind="header"){
 const re=new RegExp("^(?:private )?(?:theorem|def|abbrev)\\s+"+name+"\\b","m"),m=re.exec(s);
 if(!m)throw Error("Missing declaration "+name);
 const start=m.index;
 if(kind==="header"&&/^(?:private )?theorem\b/.test(m[0])){const end=s.indexOf(":=",start);if(end<0)throw Error("No header end");return s.slice(start,end+2);}
 const after=s.slice(start),next=/\n(?=(?:\/--|\/-!|(?:private )?(?:theorem|def|abbrev)\s|macro\s|namespace\s|end\s|#print\s))/.exec(after);
 return (next?after.slice(0,next.index):after).trimEnd();
}
