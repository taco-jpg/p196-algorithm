const run=new Function(checker+"return authorIncomingOneSevenThird;")();
const result=run(JSON.parse(input));
return JSON.stringify(result,null,2)+"\n";
