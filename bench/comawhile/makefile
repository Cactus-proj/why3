if:
	echo "" > vc_size_if
	hyperfine \
		 --runs 10 \
		 --parameter-scan num_if 2 18 \
		 --setup './if.sh {num_if}' \
		 --cleanup 'why3 prove --debug coma_no_merge if_{num_if}.cw | wc -w | xargs -I++ echo "{num_if} ++" >> vc_size_if' \
		 --export-json if.json \
		 'why3 prove --debug coma_no_merge if_{num_if}.cw'
	cat vc_size_if

set:
	echo "" > vc_size_set
	hyperfine \
		 --runs 10 \
		 --parameter-scan num_var 2 23 \
		 --setup './set.sh {num_var}' \
		 --cleanup 'why3 prove --debug coma_no_merge set_{num_var}.cw | wc -w | xargs -I++ echo "{num_var} ++" >> vc_size_set' \
		 --export-json set.json \
		 'why3 prove --debug coma_no_merge set_{num_var}.cw'
	cat vc_size_set
