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

out="if_${1}.cw"

echo "" > ${out}

seq=$(seq 1 ${1})

for i in ${seq}; do echo "param p${i}: int;"             >> ${out}; done
for i in ${seq}; do echo "let x${i}: int = p${i};"       >> ${out}; done
for i in ${seq}; do echo "if x${i}<>0 then x${i}=0; fi;" >> ${out}; done


echo "assert {" >> ${out}
echo "    x1" >> ${out}

for i in $(seq 2 ${1}); do echo "  = x${i}" >> ${out}; done

echo "};" >> ${out}
echo "halt;" >> ${out}

# cat ${out}
# why3 prove --debug coma_no_merge ${out} | tee "${out}_vc" | wc -w
