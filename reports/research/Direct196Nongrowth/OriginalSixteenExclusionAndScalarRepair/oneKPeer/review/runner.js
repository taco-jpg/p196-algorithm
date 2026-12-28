function runOneK(checker,inputRaw){const input=JSON.parse(inputRaw);return new Function("input",checker)(input);}
return runOneK(checker,inputRaw);
