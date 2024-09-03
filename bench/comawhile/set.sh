#!/bin/sh

# $1 is the number of variables generated

if [ -z "${1}" ]; then
  echo "No argument supplied"
  exit 1
fi

if [ "${1}" -lt 2 ]; then
  echo "Argument must be at least 2"
  exit 1
fi

out="set_${1}.cw"

echo "" > ${out}
echo "use int.Int"      >> ${out}
echo "param p: int;"    >> ${out}
echo "let x1: int = p;" >> ${out}

seq=$(seq 2 ${1})

for i in ${seq}; do echo "let x$((i--)): int = x${i} + x${i};" >> ${out}; done

echo "assert { p > 0 -> x${1} > p };" >> ${out}
echo "halt;" >> ${out}

cat ${out}
