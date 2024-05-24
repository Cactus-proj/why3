        .text
        .globl main
         isqrt:
                xorq %rax, %rax
                movq $1, %rcx
                jmp T1
         L1:
                incq %rax
                leaq 1(%rcx, %rax, 2), %rcx
         T1:
                cmpq %rdi, %rcx
                jle L1
                ret
         main:
                pushq %rbx
                movq $0, %rbx
         .L2:
                movq %rbx, %rdi
                call isqrt
                movq $format, %rdi
                movq %rbx, %rsi
                movq %rax, %rdx
                xorq %rax, %rax
                call printf
                incq %rbx
                cmpq $20, %rbx
                jle .L2
                xorq %rax, %rax
                popq %rbx
                ret
                .ident 
                .abort 

         
                .data
format:
                .string "sqrt(%2d) = %2d\n"
                